import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P073_1799D2_hot_start_up_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 300000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 300000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i prog (0 : Int))) ∧ ((Znth i prog (0 : Int)) <= k)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((1 <= (Znth i hot_costs (0 : Int))) ∧ ((Znth i hot_costs (0 : Int)) <= (Znth i cold_costs (0 : Int)))) ∧ ((Znth i cold_costs (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (((@Zlength Int) (hot_costs)) = k)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.undef_full d (k + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  (int64Array.seg d (0 : Int) (j + 1) (initialized ++ (4557430888798830399 :: (@List.nil Int))))
  ** (int64Array.undef_seg d (j + 1) (k + 1))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  (int64Array.seg d (0 : Int) (j + 1) (initialized ++ (4557430888798830399 :: (@List.nil Int))))
  ** (int64Array.undef_seg d (j + 1) (k + 1))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.seg d (0 : Int) j initialized)
  ** (int64Array.undef_seg d j (k + 1))
|--
  “ (4557430888798830399 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 4557430888798830399) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.seg d (0 : Int) j initialized)
  ** (int64Array.undef_seg d j (k + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.seg d (0 : Int) j initialized)
  ** (int64Array.undef_seg d j (k + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  ((( &( "mind" ) )) # Int64 |->_)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
  ** ((( &( "off" ) )) # Int64 |-> ((Znth (Znth (0 : Int) prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (int64Array.full d j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (initialized)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  ((( &( "off" ) )) # Int64 |->_)
  ** (int64Array.full d j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (initialized)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "mind" ) )) # Int64 |-> ((0 : Int)))
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
  ** ((( &( "off" ) )) # Int64 |-> ((Znth (Znth (0 : Int) prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (int64Array.full d j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (initialized)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (dp)) = (k + 1))) (PreH14 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH15 : (i <= off)) (PreH16 : (off <= (i * 1000000000))) (PreH17 : (((-i) * 1000000000) <= mind)) (PreH18 : (mind <= (0 : Int))) (PreH19 : (i <= (mind + off))) (PreH20 : ((mind + off) <= (i * 1000000000))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH22 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "y" ) )) # Int |->_)
  ** (intArray.full a n prog)
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (dp)) = (k + 1))) (PreH14 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH15 : (i <= off)) (PreH16 : (off <= (i * 1000000000))) (PreH17 : (((-i) * 1000000000) <= mind)) (PreH18 : (mind <= (0 : Int))) (PreH19 : (i <= (mind + off))) (PreH20 : ((mind + off) <= (i * 1000000000))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH22 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "y" ) )) # Int |->_)
  ** (intArray.full a n prog)
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full d (k + 1) dp)
|--
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full d (k + 1) dp)
|--
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full d (k + 1) dp)
|--
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full d (k + 1) dp)
|--
  “ ((-9223372036854775808) <= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "candB" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ ((mind + off) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (mind + off)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |->_)
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |->_)
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |->_)
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |->_)
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ ((-9223372036854775808) <= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "candB" ) )) # Int64 |->_)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ ((mind + off) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (mind + off)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ (4557430888798830399 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 4557430888798830399) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (4557430888798830399 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 4557430888798830399) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** ((( &( "viaHot" ) )) # Int64 |->_)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** ((( &( "viaHot" ) )) # Int64 |->_)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** ((( &( "viaHot" ) )) # Int64 |->_)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** ((( &( "viaHot" ) )) # Int64 |->_)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((-9223372036854775808) <= (((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** ((( &( "viaHot" ) )) # Int64 |->_)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ (((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** ((( &( "viaHot" ) )) # Int64 |->_)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** ((( &( "viaHot" ) )) # Int64 |->_)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** ((( &( "viaHot" ) )) # Int64 |->_)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_20_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** ((( &( "viaHot" ) )) # Int64 |->_)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((-9223372036854775808) <= (((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** ((( &( "viaHot" ) )) # Int64 |->_)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_22_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_22_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_23_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_23_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_24_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_24_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_26_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_26_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_27_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_27_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((-9223372036854775808) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ”
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ”
)

noncomputable def solver_safety_wit_29_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_29_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((-9223372036854775808) <= ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ”
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ”
)

noncomputable def solver_safety_wit_30_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_30_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((-9223372036854775808) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ”
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ”
)

noncomputable def solver_safety_wit_32_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_32_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
|--
  “ ((-9223372036854775808) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "ny" ) )) # Int64 |->_)
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** ((( &( "candB" ) )) # Int64 |-> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "costA" ) )) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (intArray.full a n prog)
  ** ((( &( "y" ) )) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth i prog (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x = y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH37 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "costA" ) )) # Int64 |-> (costA))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** ((( &( "candB" ) )) # Int64 |-> (candB))
  ** ((( &( "ny" ) )) # Int64 |-> (ny))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ False ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "costA" ) )) # Int64 |-> (costA))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** ((( &( "candB" ) )) # Int64 |-> (candB))
  ** ((( &( "ny" ) )) # Int64 |-> (ny))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ False ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x = y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (ny))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x = y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (ny))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH38 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH39 : (ny = (candB - off))) (PreH40 : (((-(i + 1)) * 1000000000) <= ny)) (PreH41 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH42 : ((i + 1) <= (ny + off))) (PreH43 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH45 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH46 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (ny))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH38 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH39 : (ny = (candB - off))) (PreH40 : (((-(i + 1)) * 1000000000) <= ny)) (PreH41 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH42 : ((i + 1) <= (ny + off))) (PreH43 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH45 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH46 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (ny))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x = y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x = y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH38 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH39 : (ny = (candB - off))) (PreH40 : (((-(i + 1)) * 1000000000) <= ny)) (PreH41 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH42 : ((i + 1) <= (ny + off))) (PreH43 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH45 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH46 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH38 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH39 : (ny = (candB - off))) (PreH40 : (((-(i + 1)) * 1000000000) <= ny)) (PreH41 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH42 : ((i + 1) <= (ny + off))) (PreH43 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH45 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH46 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x = y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH37 : (ny = (candB - off))) (PreH38 : (((-(i + 1)) * 1000000000) <= ny)) (PreH39 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH40 : ((i + 1) <= (ny + off))) (PreH41 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH44 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x = y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH37 : (ny = (candB - off))) (PreH38 : (((-(i + 1)) * 1000000000) <= ny)) (PreH39 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH40 : ((i + 1) <= (ny + off))) (PreH41 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH44 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x = y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH37 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x = y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH37 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x ≠ y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH37 : (ny = (candB - off))) (PreH38 : (((-(i + 1)) * 1000000000) <= ny)) (PreH39 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH40 : ((i + 1) <= (ny + off))) (PreH41 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH44 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x ≠ y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH37 : (ny = (candB - off))) (PreH38 : (((-(i + 1)) * 1000000000) <= ny)) (PreH39 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH40 : ((i + 1) <= (ny + off))) (PreH41 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH44 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x ≠ y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH37 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x ≠ y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH37 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (dp)) = (k + 1))) (PreH14 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH15 : (i <= off)) (PreH16 : (off <= (i * 1000000000))) (PreH17 : (((-i) * 1000000000) <= mind)) (PreH18 : (mind <= (0 : Int))) (PreH19 : (i <= (mind + off))) (PreH20 : ((mind + off) <= (i * 1000000000))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH22 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cold" ) )) # Ptr |-> (cold))
  ** ((( &( "hot" ) )) # Ptr |-> (hot))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "off" ) )) # Int64 |-> (off))
  ** ((( &( "mind" ) )) # Int64 |-> (mind))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ ((mind + off) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (mind + off)) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 300000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 300000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i prog (0 : Int))) ∧ ((Znth i prog (0 : Int)) <= k)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((1 <= (Znth i hot_costs (0 : Int))) ∧ ((Znth i hot_costs (0 : Int)) <= (Znth i cold_costs (0 : Int)))) ∧ ((Znth i cold_costs (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (((@Zlength Int) (hot_costs)) = k)) ,
  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.undef_full d (k + 1))
|--
  EX initialized : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ (((@Zlength Int) (initialized)) = (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (0 : Int))) -> ((Znth q initialized (0 : Int)) = 4557430888798830399)) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.seg d (0 : Int) (0 : Int) initialized)
  ** (int64Array.undef_seg d (0 : Int) (k + 1))
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 300000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 300000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i prog (0 : Int))) ∧ ((Znth i prog (0 : Int)) <= k)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((1 <= (Znth i hot_costs (0 : Int))) ∧ ((Znth i hot_costs (0 : Int)) <= (Znth i cold_costs (0 : Int)))) ∧ ((Znth i cold_costs (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (((@Zlength Int) (hot_costs)) = k)) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (0 : Int))) -> ((Znth q (@List.nil Int) (0 : Int)) = 4557430888798830399)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 300000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 300000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i prog (0 : Int))) ∧ ((Znth i prog (0 : Int)) <= k)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((1 <= (Znth i hot_costs (0 : Int))) ∧ ((Znth i hot_costs (0 : Int)) <= (Znth i cold_costs (0 : Int)))) ∧ ((Znth i cold_costs (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (((@Zlength Int) (hot_costs)) = k)) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q < (0 : Int))) -> ((Znth q (@List.nil Int) (0 : Int)) = 4557430888798830399))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 300000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 300000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i prog (0 : Int))) ∧ ((Znth i prog (0 : Int)) <= k)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((1 <= (Znth i hot_costs (0 : Int))) ∧ ((Znth i hot_costs (0 : Int)) <= (Znth i cold_costs (0 : Int)))) ∧ ((Znth i cold_costs (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (((@Zlength Int) (hot_costs)) = k)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  (int64Array.seg d (0 : Int) (j + 1) (initialized ++ (4557430888798830399 :: (@List.nil Int))))
  ** (int64Array.undef_seg d (j + 1) (k + 1))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  EX initialized_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (k + 1)) ” &&
  “ (((@Zlength Int) (initialized_2)) = (j + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (j + 1))) -> ((Znth q initialized_2 (0 : Int)) = 4557430888798830399)) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.seg d (0 : Int) (j + 1) initialized_2)
  ** (int64Array.undef_seg d (j + 1) (k + 1))
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (j + 1))) -> ((Znth q (initialized ++ (4557430888798830399 :: (@List.nil Int))) (0 : Int)) = 4557430888798830399)) ” &&
  “ (((@Zlength Int) ((initialized ++ (4557430888798830399 :: (@List.nil Int))))) = (j + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q < (j + 1))) -> ((Znth q (initialized ++ (4557430888798830399 :: (@List.nil Int))) (0 : Int)) = 4557430888798830399))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  (((@Zlength Int) ((initialized ++ (4557430888798830399 :: (@List.nil Int))))) = (j + 1))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full d j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (initialized)))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  EX dp : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (1 <= (Znth (Znth (0 : Int) prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) ” &&
  “ ((Znth (Znth (0 : Int) prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) <= (1 * 1000000000)) ” &&
  “ (((-1) * 1000000000) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (1 <= ((0 : Int) + (Znth (Znth (0 : Int) prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ” &&
  “ (((0 : Int) + (Znth (Znth (0 : Int) prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (1 * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-1) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (1 * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs 1 dp (Znth (Znth (0 : Int) prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) (0 : Int)) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  (int64Array.full d j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (initialized)))
|--
  EX dp : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (1 <= (Znth (Znth (0 : Int) prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) ” &&
  “ ((Znth (Znth (0 : Int) prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) <= (1 * 1000000000)) ” &&
  “ (((-1) * 1000000000) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (1 <= ((0 : Int) + (Znth (Znth (0 : Int) prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ” &&
  “ (((0 : Int) + (Znth (Znth (0 : Int) prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (1 * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-1) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (1 * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs 1 dp (Znth (Znth (0 : Int) prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) (0 : Int)) ”
  &&  (int64Array.full d (k + 1) dp)
)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
|--
  EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth i prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= (Znth i prog (0 : Int))) ” &&
  “ ((Znth i prog (0 : Int)) <= k) ” &&
  “ (1 <= (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) <= k) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)) = ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))) ” &&
  “ (1 <= (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)) <= 1000000000) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ (i <= ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ” &&
  “ (((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ” &&
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= (i * 1000000000))))) ” &&
  “ ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) -> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) ” &&
  “ ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) = (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int))))) ” &&
  “ (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) = ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ (((-(i + 1)) * 1000000000) <= ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ ((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp_2 ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind) ” &&
  “ (((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))) ” &&
  “ (((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind)) ” &&
  “ ((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) >= (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind)) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2)
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  TT && emp 
|--
  “ ((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) >= (Znth (Znth (i - 1) prog (0 : Int)) dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind)) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind) ” &&
  “ ((i + 1) <= (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ ((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= ((i + 1) * 1000000000)) ” &&
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)) <= 1000000000) ” &&
  “ (1 <= (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) >= (Znth (Znth (i - 1) prog (0 : Int)) dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind))

noncomputable def solver_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (NormalizedScheduleState prog cold_costs hot_costs i dp ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind)

noncomputable def solver_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((i + 1) <= (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))

noncomputable def solver_entail_wit_4_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= ((i + 1) * 1000000000))

noncomputable def solver_entail_wit_4_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= ((i + 1) * 1000000000))

noncomputable def solver_entail_wit_4_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((i + 1) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))

noncomputable def solver_entail_wit_4_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)) <= 1000000000)

noncomputable def solver_entail_wit_4_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (1 <= (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
|--
  EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth i prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= (Znth i prog (0 : Int))) ” &&
  “ ((Znth i prog (0 : Int)) <= k) ” &&
  “ (1 <= (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) <= k) ” &&
  “ ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) = ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int)))) ” &&
  “ (1 <= (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) <= 1000000000) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ (i <= ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ” &&
  “ (((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ” &&
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= (i * 1000000000))))) ” &&
  “ ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) -> ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) ” &&
  “ ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) = (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int))))) ” &&
  “ (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) = ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ (((-(i + 1)) * 1000000000) <= ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ ((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp_2 ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind) ” &&
  “ (((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))) ” &&
  “ (((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind)) ” &&
  “ ((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) >= (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind)) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2)
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  TT && emp 
|--
  “ ((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) >= (Znth (Znth (i - 1) prog (0 : Int)) dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind)) ” &&
  “ (((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp (0 : Int))) ∧ (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (dp)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind) ” &&
  “ ((i + 1) <= (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ ((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= ((i + 1) * 1000000000)) ” &&
  “ (((-(i + 1)) * 1000000000) <= ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) <= 1000000000) ” &&
  “ (1 <= (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) >= (Znth (Znth (i - 1) prog (0 : Int)) dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind))

noncomputable def solver_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp (0 : Int))) ∧ (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (dp)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))))

noncomputable def solver_entail_wit_4_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (NormalizedScheduleState prog cold_costs hot_costs i dp ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind)

noncomputable def solver_entail_wit_4_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((i + 1) <= (((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))

noncomputable def solver_entail_wit_4_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= ((i + 1) * 1000000000))

noncomputable def solver_entail_wit_4_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (((-(i + 1)) * 1000000000) <= ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))

noncomputable def solver_entail_wit_4_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((i + 1) * 1000000000))

noncomputable def solver_entail_wit_4_2_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((i + 1) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))

noncomputable def solver_entail_wit_4_2_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) <= 1000000000)

noncomputable def solver_entail_wit_4_2_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) < ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (1 <= (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))

noncomputable def solver_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
|--
  (EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth i prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= (Znth i prog (0 : Int))) ” &&
  “ ((Znth i prog (0 : Int)) <= k) ” &&
  “ (1 <= (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) <= k) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)) = ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))) ” &&
  “ (1 <= (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)) <= 1000000000) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ (i <= ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ” &&
  “ (((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ” &&
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) -> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) = ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) = (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ (((-(i + 1)) * 1000000000) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp_2 ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind)) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) >= (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind)) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2))
  ||
  (EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth i prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= (Znth i prog (0 : Int))) ” &&
  “ ((Znth i prog (0 : Int)) <= k) ” &&
  “ (1 <= (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) <= k) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)) = ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))) ” &&
  “ (1 <= (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)) <= 1000000000) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ (i <= ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ” &&
  “ (((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ” &&
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) -> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) = (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int))))) ” &&
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) = (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ (((-(i + 1)) * 1000000000) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp_2 ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind)) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) >= (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind)) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2))

noncomputable def solver_entail_wit_4_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((((Znth (Znth i prog (0 : Int)) dp (0 : Int)) + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) >= ((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (PreH2 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH3 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (prog)))) (PreH10 : (k = ((@Zlength Int) (cold_costs)))) (PreH11 : (k = ((@Zlength Int) (hot_costs)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (dp)) = (k + 1))) (PreH17 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH18 : (i <= off)) (PreH19 : (off <= (i * 1000000000))) (PreH20 : (((-i) * 1000000000) <= mind)) (PreH21 : (mind <= (0 : Int))) (PreH22 : (i <= (mind + off))) (PreH23 : ((mind + off) <= (i * 1000000000))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH25 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
|--
  (EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth i prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= (Znth i prog (0 : Int))) ” &&
  “ ((Znth i prog (0 : Int)) <= k) ” &&
  “ (1 <= (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) <= k) ” &&
  “ ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) = ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int)))) ” &&
  “ (1 <= (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) <= 1000000000) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ (i <= ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ” &&
  “ (((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ” &&
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) -> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) = ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) = (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ (((-(i + 1)) * 1000000000) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp_2 ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind)) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) >= (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind)) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2))
  ||
  (EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth i prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= (Znth i prog (0 : Int))) ” &&
  “ ((Znth i prog (0 : Int)) <= k) ” &&
  “ (1 <= (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) <= k) ” &&
  “ ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) = ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int)))) ” &&
  “ (1 <= (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) <= 1000000000) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ (i <= ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ” &&
  “ (((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ” &&
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) -> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) = (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int))))) ” &&
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) = (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ (((-(i + 1)) * 1000000000) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp_2 ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind)) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) >= (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind)) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2))

noncomputable def solver_entail_wit_4_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (intArray.full a n prog)
|--
  (EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth i prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= (Znth i prog (0 : Int))) ” &&
  “ ((Znth i prog (0 : Int)) <= k) ” &&
  “ (1 <= (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) <= k) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)) = ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))) ” &&
  “ (1 <= (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)) <= 1000000000) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ (i <= ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ” &&
  “ (((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ” &&
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) -> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) = ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) = (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ (((-(i + 1)) * 1000000000) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp_2 ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind)) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) >= (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind)) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2))
  ||
  (EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth i prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= (Znth i prog (0 : Int))) ” &&
  “ ((Znth i prog (0 : Int)) <= k) ” &&
  “ (1 <= (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) <= k) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)) = ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))) ” &&
  “ (1 <= (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)) <= 1000000000) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ (i <= ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ” &&
  “ (((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) ” &&
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) -> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) = (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int))))) ” &&
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) = (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ (((-(i + 1)) * 1000000000) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp_2 ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))))) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind)) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int)))) >= (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))) mind)) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2))

noncomputable def solver_entail_wit_4_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) >= 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  (EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth i prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= (Znth i prog (0 : Int))) ” &&
  “ ((Znth i prog (0 : Int)) <= k) ” &&
  “ (1 <= (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) <= k) ” &&
  “ ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) = ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int)))) ” &&
  “ (1 <= (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) <= 1000000000) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ (i <= ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ” &&
  “ (((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ” &&
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) -> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) = ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) = (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ (((-(i + 1)) * 1000000000) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp_2 ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind)) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) >= (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind)) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2))
  ||
  (EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth i prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= (Znth i prog (0 : Int))) ” &&
  “ ((Znth i prog (0 : Int)) <= k) ” &&
  “ (1 <= (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (i - 1) prog (0 : Int)) <= k) ” &&
  “ ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) = ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int)))) ” &&
  “ (1 <= (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)) <= 1000000000) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ (i <= ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ” &&
  “ (((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) ” &&
  “ ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= ((mind + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) -> (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) <= (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ ((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) < 4557430888798830399) ” &&
  “ (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) = (((Znth (Znth i prog (0 : Int)) dp_2 (0 : Int)) + ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + ((@Znth Int) ((Znth i prog (0 : Int))) (((0 : Int) :: hot_costs)) ((0 : Int))))) ” &&
  “ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) = (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ (((-(i + 1)) * 1000000000) <= (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) + (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp_2 ((off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) (((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))))) ” &&
  “ ((((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) < (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) ∧ ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) ((Znth (i - 1) prog (0 : Int))) ((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))) (dp_2)) (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind)) ” &&
  “ (((((mind + off) + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) - (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int)))) >= (Znth (Znth (i - 1) prog (0 : Int)) dp_2 (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 (off + (Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))) mind)) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2))

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x = y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-(i + 1)) * 1000000000) <= ny) ” &&
  “ (ny <= (0 : Int)) ” &&
  “ ((i + 1) <= (ny + off)) ” &&
  “ ((ny + off) <= ((i + 1) * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= ((i + 1) * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 off ny) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2)
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x = y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int))) ∧ ((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) <= ((i + 1) * 1000000000))))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (x) ((candB - off)) (dp)) (0 : Int)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (x) ((candB - off)) (dp)))) = (k + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x = y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int))) ∧ ((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) <= ((i + 1) * 1000000000)))))

noncomputable def solver_entail_wit_5_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x = y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (x) ((candB - off)) (dp)) (0 : Int)) = (0 : Int))

noncomputable def solver_entail_wit_5_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x = y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (((@Zlength Int) (((@replace_Znth Int) (x) ((candB - off)) (dp)))) = (k + 1))

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH38 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH39 : (ny = (candB - off))) (PreH40 : (((-(i + 1)) * 1000000000) <= ny)) (PreH41 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH42 : ((i + 1) <= (ny + off))) (PreH43 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH45 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH46 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-(i + 1)) * 1000000000) <= ny) ” &&
  “ (ny <= (0 : Int)) ” &&
  “ ((i + 1) <= (ny + off)) ” &&
  “ ((ny + off) <= ((i + 1) * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= ((i + 1) * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 off ny) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2)
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH38 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH39 : (ny = (candB - off))) (PreH40 : (((-(i + 1)) * 1000000000) <= ny)) (PreH41 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH42 : ((i + 1) <= (ny + off))) (PreH43 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH45 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH46 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int))) ∧ ((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) <= ((i + 1) * 1000000000))))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (y) ((candB - off)) (dp)) (0 : Int)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (y) ((candB - off)) (dp)))) = (k + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH38 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH39 : (ny = (candB - off))) (PreH40 : (((-(i + 1)) * 1000000000) <= ny)) (PreH41 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH42 : ((i + 1) <= (ny + off))) (PreH43 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH45 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH46 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int))) ∧ ((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) <= ((i + 1) * 1000000000)))))

noncomputable def solver_entail_wit_5_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH38 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH39 : (ny = (candB - off))) (PreH40 : (((-(i + 1)) * 1000000000) <= ny)) (PreH41 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH42 : ((i + 1) <= (ny + off))) (PreH43 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH45 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH46 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (y) ((candB - off)) (dp)) (0 : Int)) = (0 : Int))

noncomputable def solver_entail_wit_5_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH38 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH39 : (ny = (candB - off))) (PreH40 : (((-(i + 1)) * 1000000000) <= ny)) (PreH41 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH42 : ((i + 1) <= (ny + off))) (PreH43 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH45 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH46 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (((@Zlength Int) (((@replace_Znth Int) (y) ((candB - off)) (dp)))) = (k + 1))

noncomputable def solver_entail_wit_5_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x = y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-(i + 1)) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ ((i + 1) <= (mind + off)) ” &&
  “ ((mind + off) <= ((i + 1) * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= ((i + 1) * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 off mind) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2)
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x = y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int))) ∧ ((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) <= ((i + 1) * 1000000000))))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (x) ((candB - off)) (dp)) (0 : Int)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (x) ((candB - off)) (dp)))) = (k + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x = y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int))) ∧ ((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) <= ((i + 1) * 1000000000)))))

noncomputable def solver_entail_wit_5_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x = y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (x) ((candB - off)) (dp)) (0 : Int)) = (0 : Int))

noncomputable def solver_entail_wit_5_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x = y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (((@Zlength Int) (((@replace_Znth Int) (x) ((candB - off)) (dp)))) = (k + 1))

noncomputable def solver_entail_wit_5_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-(i + 1)) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ ((i + 1) <= (mind + off)) ” &&
  “ ((mind + off) <= ((i + 1) * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= ((i + 1) * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 off mind) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2)
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int))) ∧ ((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) <= ((i + 1) * 1000000000))))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (y) ((candB - off)) (dp)) (0 : Int)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (y) ((candB - off)) (dp)))) = (k + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int))) ∧ ((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) <= ((i + 1) * 1000000000)))))

noncomputable def solver_entail_wit_5_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (y) ((candB - off)) (dp)) (0 : Int)) = (0 : Int))

noncomputable def solver_entail_wit_5_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (((@Zlength Int) (((@replace_Znth Int) (y) ((candB - off)) (dp)))) = (k + 1))

noncomputable def solver_entail_wit_5_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH38 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH39 : (ny = (candB - off))) (PreH40 : (((-(i + 1)) * 1000000000) <= ny)) (PreH41 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH42 : ((i + 1) <= (ny + off))) (PreH43 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH45 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH46 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) ((@replace_Znth Int) (y) (ny) (dp)))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-(i + 1)) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ ((i + 1) <= (mind + off)) ” &&
  “ ((mind + off) <= ((i + 1) * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= ((i + 1) * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 off mind) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2)
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH38 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH39 : (ny = (candB - off))) (PreH40 : (((-(i + 1)) * 1000000000) <= ny)) (PreH41 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH42 : ((i + 1) <= (ny + off))) (PreH43 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH45 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH46 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int))) ∧ ((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) <= ((i + 1) * 1000000000))))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (y) ((candB - off)) (dp)) (0 : Int)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (y) ((candB - off)) (dp)))) = (k + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH38 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH39 : (ny = (candB - off))) (PreH40 : (((-(i + 1)) * 1000000000) <= ny)) (PreH41 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH42 : ((i + 1) <= (ny + off))) (PreH43 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH45 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH46 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int))) ∧ ((Znth q ((@replace_Znth Int) (y) (ny) (dp)) (0 : Int)) <= ((i + 1) * 1000000000)))))

noncomputable def solver_entail_wit_5_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH38 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH39 : (ny = (candB - off))) (PreH40 : (((-(i + 1)) * 1000000000) <= ny)) (PreH41 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH42 : ((i + 1) <= (ny + off))) (PreH43 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH45 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH46 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (y) ((candB - off)) (dp)) (0 : Int)) = (0 : Int))

noncomputable def solver_entail_wit_5_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= mind)) (PreH2 : (ny < (Znth y dp (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : (x = (Znth i prog (0 : Int)))) (PreH15 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH16 : (1 <= x)) (PreH17 : (x <= k)) (PreH18 : (1 <= y)) (PreH19 : (y <= k)) (PreH20 : (x ≠ y)) (PreH21 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH22 : (1 <= costA)) (PreH23 : (costA <= 1000000000)) (PreH24 : (((@Zlength Int) (dp)) = (k + 1))) (PreH25 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH26 : (i <= (off - costA))) (PreH27 : ((off - costA) <= (i * 1000000000))) (PreH28 : ((i + 1) <= off)) (PreH29 : (off <= ((i + 1) * 1000000000))) (PreH30 : (((-i) * 1000000000) <= mind)) (PreH31 : (mind <= (0 : Int))) (PreH32 : (i <= (mind + (off - costA)))) (PreH33 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH34 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH35 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH37 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH38 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH39 : (ny = (candB - off))) (PreH40 : (((-(i + 1)) * 1000000000) <= ny)) (PreH41 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH42 : ((i + 1) <= (ny + off))) (PreH43 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH45 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH46 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (((@Zlength Int) (((@replace_Znth Int) (y) ((candB - off)) (dp)))) = (k + 1))

noncomputable def solver_entail_wit_5_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x = y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH37 : (ny = (candB - off))) (PreH38 : (((-(i + 1)) * 1000000000) <= ny)) (PreH39 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH40 : ((i + 1) <= (ny + off))) (PreH41 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH44 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-(i + 1)) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ ((i + 1) <= (mind + off)) ” &&
  “ ((mind + off) <= ((i + 1) * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= ((i + 1) * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 off mind) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2)
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x = y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH37 : (ny = (candB - off))) (PreH38 : (((-(i + 1)) * 1000000000) <= ny)) (PreH39 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH40 : ((i + 1) <= (ny + off))) (PreH41 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH44 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= ((i + 1) * 1000000000))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x = y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH37 : (ny = (candB - off))) (PreH38 : (((-(i + 1)) * 1000000000) <= ny)) (PreH39 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH40 : ((i + 1) <= (ny + off))) (PreH41 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH44 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= ((i + 1) * 1000000000)))))

noncomputable def solver_entail_wit_5_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x = y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH37 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-(i + 1)) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ ((i + 1) <= (mind + off)) ” &&
  “ ((mind + off) <= ((i + 1) * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= ((i + 1) * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 off mind) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2)
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x = y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH37 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= ((i + 1) * 1000000000))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x = y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH37 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= ((i + 1) * 1000000000)))))

noncomputable def solver_entail_wit_5_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x ≠ y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH37 : (ny = (candB - off))) (PreH38 : (((-(i + 1)) * 1000000000) <= ny)) (PreH39 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH40 : ((i + 1) <= (ny + off))) (PreH41 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH44 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-(i + 1)) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ ((i + 1) <= (mind + off)) ” &&
  “ ((mind + off) <= ((i + 1) * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= ((i + 1) * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 off mind) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2)
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x ≠ y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH37 : (ny = (candB - off))) (PreH38 : (((-(i + 1)) * 1000000000) <= ny)) (PreH39 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH40 : ((i + 1) <= (ny + off))) (PreH41 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH44 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= ((i + 1) * 1000000000))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x ≠ y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH37 : (ny = (candB - off))) (PreH38 : (((-(i + 1)) * 1000000000) <= ny)) (PreH39 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH40 : ((i + 1) <= (ny + off))) (PreH41 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH44 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= ((i + 1) * 1000000000)))))

noncomputable def solver_entail_wit_5_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x ≠ y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH37 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  EX dp_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (dp_2)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-(i + 1)) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ ((i + 1) <= (mind + off)) ” &&
  “ ((mind + off) <= ((i + 1) * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp_2 (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp_2 (0 : Int))) ∧ ((Znth q dp_2 (0 : Int)) <= ((i + 1) * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp_2 off mind) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp_2)
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x ≠ y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH37 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= ((i + 1) * 1000000000))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny >= (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x ≠ y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH37 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-(i + 1)) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= ((i + 1) * 1000000000)))))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (dp)) = (k + 1))) (PreH14 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH15 : (i <= off)) (PreH16 : (off <= (i * 1000000000))) (PreH17 : (((-i) * 1000000000) <= mind)) (PreH18 : (mind <= (0 : Int))) (PreH19 : (i <= (mind + off))) (PreH20 : ((mind + off) <= (i * 1000000000))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH22 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ (Spec prog cold_costs hot_costs (mind + off)) ”
  &&  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full_shape d (k + 1))
) ∨
(
forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (dp)) = (k + 1))) (PreH14 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH15 : (i <= off)) (PreH16 : (off <= (i * 1000000000))) (PreH17 : (((-i) * 1000000000) <= mind)) (PreH18 : (mind <= (0 : Int))) (PreH19 : (i <= (mind + off))) (PreH20 : ((mind + off) <= (i * 1000000000))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH22 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
|--
  “ (Spec prog cold_costs hot_costs (mind + off)) ”
  &&  (int64Array.full_shape d (k + 1))
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (dp)) = (k + 1))) (PreH14 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH15 : (i <= off)) (PreH16 : (off <= (i * 1000000000))) (PreH17 : (((-i) * 1000000000) <= mind)) (PreH18 : (mind <= (0 : Int))) (PreH19 : (i <= (mind + off))) (PreH20 : ((mind + off) <= (i * 1000000000))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH22 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
|--
  “ (Spec prog cold_costs hot_costs (mind + off)) ”

noncomputable def solver_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (n : Int) (k : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (dp)) = (k + 1))) (PreH14 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH15 : (i <= off)) (PreH16 : (off <= (i * 1000000000))) (PreH17 : (((-i) * 1000000000) <= mind)) (PreH18 : (mind <= (0 : Int))) (PreH19 : (i <= (mind + off))) (PreH20 : ((mind + off) <= (i * 1000000000))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH22 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
|--
  (int64Array.full_shape d (k + 1))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.seg d (0 : Int) j initialized)
  ** (int64Array.undef_seg d j (k + 1))
|--
  “ (j <= k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (k + 1)) ” &&
  “ (((@Zlength Int) (initialized)) = j) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399)) ”
  &&  (((d + (j * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg d (j + 1) (k + 1))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.seg d (0 : Int) j initialized)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.seg d (0 : Int) j initialized)
  ** (int64Array.undef_seg d j (k + 1))
|--
  “ (j > k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (k + 1)) ” &&
  “ (((@Zlength Int) (initialized)) = j) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399)) ”
  &&  (((d + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i d (0 : Int) (0 : Int) j initialized)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  (int64Array.full d j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (initialized)))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (j > k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (k + 1)) ” &&
  “ (((@Zlength Int) (initialized)) = j) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399)) ”
  &&  (((a + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) prog (0 : Int))))
  ** (intArray.missing_i a (0 : Int) (0 : Int) n prog)
  ** (int64Array.full d j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (initialized)))
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (initialized : (List Int)) (j : Int) ,
forall (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (k + 1))) (PreH13 : (((@Zlength Int) (initialized)) = j)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399))) ,
  (intArray.full a n prog)
  ** (int64Array.full d j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (initialized)))
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (j > k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (k + 1)) ” &&
  “ (((@Zlength Int) (initialized)) = j) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < j)) -> ((Znth q initialized (0 : Int)) = 4557430888798830399)) ”
  &&  (((cold + ((Znth (0 : Int) prog (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth (0 : Int) prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (int64Array.missing_i cold (Znth (0 : Int) prog (0 : Int)) (0 : Int) (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full d j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (initialized)))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (dp)) = (k + 1))) (PreH14 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH15 : (i <= off)) (PreH16 : (off <= (i * 1000000000))) (PreH17 : (((-i) * 1000000000) <= mind)) (PreH18 : (mind <= (0 : Int))) (PreH19 : (i <= (mind + off))) (PreH20 : ((mind + off) <= (i * 1000000000))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH22 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= off) ” &&
  “ (off <= (i * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + off)) ” &&
  “ ((mind + off) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp off mind) ”
  &&  (((a + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth (i - 1) prog (0 : Int))))
  ** (intArray.missing_i a (i - 1) (0 : Int) n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (dp)) = (k + 1))) (PreH14 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH15 : (i <= off)) (PreH16 : (off <= (i * 1000000000))) (PreH17 : (((-i) * 1000000000) <= mind)) (PreH18 : (mind <= (0 : Int))) (PreH19 : (i <= (mind + off))) (PreH20 : ((mind + off) <= (i * 1000000000))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH22 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= off) ” &&
  “ (off <= (i * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + off)) ” &&
  “ ((mind + off) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp off mind) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i prog (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= off) ” &&
  “ (off <= (i * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + off)) ” &&
  “ ((mind + off) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp off mind) ”
  &&  (((hot + ((Znth i prog (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (int64Array.missing_i hot (Znth i prog (0 : Int)) (0 : Int) (k + 1) ((0 : Int) :: hot_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full d (k + 1) dp)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= off) ” &&
  “ (off <= (i * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + off)) ” &&
  “ ((mind + off) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp off mind) ”
  &&  (((cold + ((Znth i prog (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (int64Array.missing_i cold (Znth i prog (0 : Int)) (0 : Int) (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= off) ” &&
  “ (off <= (i * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + off)) ” &&
  “ ((mind + off) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp off mind) ”
  &&  (((cold + ((Znth i prog (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (int64Array.missing_i cold (Znth i prog (0 : Int)) (0 : Int) (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full d (k + 1) dp)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= off) ” &&
  “ (off <= (i * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + off)) ” &&
  “ ((mind + off) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp off mind) ”
  &&  (((cold + ((Znth i prog (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: cold_costs) (0 : Int))))
  ** (int64Array.missing_i cold (Znth i prog (0 : Int)) (0 : Int) (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full d (k + 1) dp)
|--
  “ ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= off) ” &&
  “ (off <= (i * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + off)) ” &&
  “ ((mind + off) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp off mind) ”
  &&  (((d + ((Znth i prog (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth i prog (0 : Int)) dp (0 : Int))))
  ** (int64Array.missing_i d (Znth i prog (0 : Int)) (0 : Int) (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (intArray.full a n prog)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (prog)))) (PreH8 : (k = ((@Zlength Int) (cold_costs)))) (PreH9 : (k = ((@Zlength Int) (hot_costs)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Int) (dp)) = (k + 1))) (PreH15 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH16 : (i <= off)) (PreH17 : (off <= (i * 1000000000))) (PreH18 : (((-i) * 1000000000) <= mind)) (PreH19 : (mind <= (0 : Int))) (PreH20 : (i <= (mind + off))) (PreH21 : ((mind + off) <= (i * 1000000000))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH23 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= off) ” &&
  “ (off <= (i * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + off)) ” &&
  “ ((mind + off) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp off mind) ”
  &&  (((d + ((Znth i prog (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth i prog (0 : Int)) dp (0 : Int))))
  ** (int64Array.missing_i d (Znth i prog (0 : Int)) (0 : Int) (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (intArray.full a n prog)
|--
  “ ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= off) ” &&
  “ (off <= (i * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + off)) ” &&
  “ ((mind + off) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp off mind) ”
  &&  (((d + ((Znth i prog (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth i prog (0 : Int)) dp (0 : Int))))
  ** (int64Array.missing_i d (Znth i prog (0 : Int)) (0 : Int) (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (intArray.full a n prog)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (intArray.full a n prog)
|--
  “ ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399) ” &&
  “ ((Znth i prog (0 : Int)) = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= off) ” &&
  “ (off <= (i * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + off)) ” &&
  “ ((mind + off) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp off mind) ”
  &&  (((hot + ((Znth i prog (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (int64Array.missing_i hot (Znth i prog (0 : Int)) (0 : Int) (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399) ” &&
  “ ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= off) ” &&
  “ (off <= (i * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + off)) ” &&
  “ ((mind + off) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp off mind) ”
  &&  (((d + ((Znth i prog (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth i prog (0 : Int)) dp (0 : Int))))
  ** (int64Array.missing_i d (Znth i prog (0 : Int)) (0 : Int) (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (off : Int) (mind : Int) ,
forall (PreH1 : ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399)) (PreH2 : ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (prog)))) (PreH9 : (k = ((@Zlength Int) (cold_costs)))) (PreH10 : (k = ((@Zlength Int) (hot_costs)))) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (dp)) = (k + 1))) (PreH16 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH17 : (i <= off)) (PreH18 : (off <= (i * 1000000000))) (PreH19 : (((-i) * 1000000000) <= mind)) (PreH20 : (mind <= (0 : Int))) (PreH21 : (i <= (mind + off))) (PreH22 : ((mind + off) <= (i * 1000000000))) (PreH23 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH24 : (NormalizedScheduleState prog cold_costs hot_costs i dp off mind)) ,
  (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ ((Znth (Znth i prog (0 : Int)) dp (0 : Int)) < 4557430888798830399) ” &&
  “ ((Znth i prog (0 : Int)) ≠ (Znth (i - 1) prog (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= off) ” &&
  “ (off <= (i * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + off)) ” &&
  “ ((mind + off) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp off mind) ”
  &&  (((hot + ((Znth i prog (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth i prog (0 : Int)) ((0 : Int) :: hot_costs) (0 : Int))))
  ** (int64Array.missing_i hot (Znth i prog (0 : Int)) (0 : Int) (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (intArray.full a n prog)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 300000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 300000)) (PreH5 : (n = ((@Zlength Int) (prog)))) (PreH6 : (k = ((@Zlength Int) (cold_costs)))) (PreH7 : (k = ((@Zlength Int) (hot_costs)))) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i < n)) (PreH12 : (x = (Znth i prog (0 : Int)))) (PreH13 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH14 : (1 <= x)) (PreH15 : (x <= k)) (PreH16 : (1 <= y)) (PreH17 : (y <= k)) (PreH18 : (x = y)) (PreH19 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH20 : (1 <= costA)) (PreH21 : (costA <= 1000000000)) (PreH22 : (((@Zlength Int) (dp)) = (k + 1))) (PreH23 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH24 : (i <= (off - costA))) (PreH25 : ((off - costA) <= (i * 1000000000))) (PreH26 : ((i + 1) <= off)) (PreH27 : (off <= ((i + 1) * 1000000000))) (PreH28 : (((-i) * 1000000000) <= mind)) (PreH29 : (mind <= (0 : Int))) (PreH30 : (i <= (mind + (off - costA)))) (PreH31 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH32 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH33 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH34 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH35 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (ny = (candB - off))) (PreH37 : (((-(i + 1)) * 1000000000) <= ny)) (PreH38 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH39 : ((i + 1) <= (ny + off))) (PreH40 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH41 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH43 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (x = (Znth i prog (0 : Int))) ” &&
  “ (y = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= x) ” &&
  “ (x <= k) ” &&
  “ (1 <= y) ” &&
  “ (y <= k) ” &&
  “ (x = y) ” &&
  “ (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))) ” &&
  “ (1 <= costA) ” &&
  “ (costA <= 1000000000) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= (off - costA)) ” &&
  “ ((off - costA) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + (off - costA))) ” &&
  “ ((mind + (off - costA)) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (ny = (candB - off)) ” &&
  “ (((-(i + 1)) * 1000000000) <= ny) ” &&
  “ ((ny + off) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= (ny + off)) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind) ” &&
  “ (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny)) ” &&
  “ (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind)) ” &&
  “ ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind)) ”
  &&  (((d + (y * sizeof(INT64)))) # Int64 |-> ((Znth y dp (0 : Int))))
  ** (int64Array.missing_i d y (0 : Int) (k + 1) dp)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 300000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 300000)) (PreH5 : (n = ((@Zlength Int) (prog)))) (PreH6 : (k = ((@Zlength Int) (cold_costs)))) (PreH7 : (k = ((@Zlength Int) (hot_costs)))) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i < n)) (PreH12 : (x = (Znth i prog (0 : Int)))) (PreH13 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH14 : (1 <= x)) (PreH15 : (x <= k)) (PreH16 : (1 <= y)) (PreH17 : (y <= k)) (PreH18 : (x = y)) (PreH19 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH20 : (1 <= costA)) (PreH21 : (costA <= 1000000000)) (PreH22 : (((@Zlength Int) (dp)) = (k + 1))) (PreH23 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH24 : (i <= (off - costA))) (PreH25 : ((off - costA) <= (i * 1000000000))) (PreH26 : ((i + 1) <= off)) (PreH27 : (off <= ((i + 1) * 1000000000))) (PreH28 : (((-i) * 1000000000) <= mind)) (PreH29 : (mind <= (0 : Int))) (PreH30 : (i <= (mind + (off - costA)))) (PreH31 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH32 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH33 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH34 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH35 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH36 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH37 : (ny = (candB - off))) (PreH38 : (((-(i + 1)) * 1000000000) <= ny)) (PreH39 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH40 : ((i + 1) <= (ny + off))) (PreH41 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH44 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (x = (Znth i prog (0 : Int))) ” &&
  “ (y = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= x) ” &&
  “ (x <= k) ” &&
  “ (1 <= y) ” &&
  “ (y <= k) ” &&
  “ (x = y) ” &&
  “ (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))) ” &&
  “ (1 <= costA) ” &&
  “ (costA <= 1000000000) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= (off - costA)) ” &&
  “ ((off - costA) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + (off - costA))) ” &&
  “ ((mind + (off - costA)) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ ((Znth x dp (0 : Int)) < 4557430888798830399) ” &&
  “ (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) ” &&
  “ (ny = (candB - off)) ” &&
  “ (((-(i + 1)) * 1000000000) <= ny) ” &&
  “ ((ny + off) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= (ny + off)) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind) ” &&
  “ (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny)) ” &&
  “ (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind)) ” &&
  “ ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind)) ”
  &&  (((d + (y * sizeof(INT64)))) # Int64 |-> ((Znth y dp (0 : Int))))
  ** (int64Array.missing_i d y (0 : Int) (k + 1) dp)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 300000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 300000)) (PreH5 : (n = ((@Zlength Int) (prog)))) (PreH6 : (k = ((@Zlength Int) (cold_costs)))) (PreH7 : (k = ((@Zlength Int) (hot_costs)))) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i < n)) (PreH12 : (x = (Znth i prog (0 : Int)))) (PreH13 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH14 : (1 <= x)) (PreH15 : (x <= k)) (PreH16 : (1 <= y)) (PreH17 : (y <= k)) (PreH18 : (x ≠ y)) (PreH19 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH20 : (1 <= costA)) (PreH21 : (costA <= 1000000000)) (PreH22 : (((@Zlength Int) (dp)) = (k + 1))) (PreH23 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH24 : (i <= (off - costA))) (PreH25 : ((off - costA) <= (i * 1000000000))) (PreH26 : ((i + 1) <= off)) (PreH27 : (off <= ((i + 1) * 1000000000))) (PreH28 : (((-i) * 1000000000) <= mind)) (PreH29 : (mind <= (0 : Int))) (PreH30 : (i <= (mind + (off - costA)))) (PreH31 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH32 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH33 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH34 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH35 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH36 : (ny = (candB - off))) (PreH37 : (((-(i + 1)) * 1000000000) <= ny)) (PreH38 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH39 : ((i + 1) <= (ny + off))) (PreH40 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH41 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH43 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (x = (Znth i prog (0 : Int))) ” &&
  “ (y = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= x) ” &&
  “ (x <= k) ” &&
  “ (1 <= y) ” &&
  “ (y <= k) ” &&
  “ (x ≠ y) ” &&
  “ (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))) ” &&
  “ (1 <= costA) ” &&
  “ (costA <= 1000000000) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= (off - costA)) ” &&
  “ ((off - costA) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + (off - costA))) ” &&
  “ ((mind + (off - costA)) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (ny = (candB - off)) ” &&
  “ (((-(i + 1)) * 1000000000) <= ny) ” &&
  “ ((ny + off) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= (ny + off)) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind) ” &&
  “ (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny)) ” &&
  “ (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind)) ” &&
  “ ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind)) ”
  &&  (((d + (y * sizeof(INT64)))) # Int64 |-> ((Znth y dp (0 : Int))))
  ** (int64Array.missing_i d y (0 : Int) (k + 1) dp)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 300000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 300000)) (PreH5 : (n = ((@Zlength Int) (prog)))) (PreH6 : (k = ((@Zlength Int) (cold_costs)))) (PreH7 : (k = ((@Zlength Int) (hot_costs)))) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i < n)) (PreH12 : (x = (Znth i prog (0 : Int)))) (PreH13 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH14 : (1 <= x)) (PreH15 : (x <= k)) (PreH16 : (1 <= y)) (PreH17 : (y <= k)) (PreH18 : (x ≠ y)) (PreH19 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH20 : (1 <= costA)) (PreH21 : (costA <= 1000000000)) (PreH22 : (((@Zlength Int) (dp)) = (k + 1))) (PreH23 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH24 : (i <= (off - costA))) (PreH25 : ((off - costA) <= (i * 1000000000))) (PreH26 : ((i + 1) <= off)) (PreH27 : (off <= ((i + 1) * 1000000000))) (PreH28 : (((-i) * 1000000000) <= mind)) (PreH29 : (mind <= (0 : Int))) (PreH30 : (i <= (mind + (off - costA)))) (PreH31 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH32 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH33 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH34 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH35 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH36 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH37 : (ny = (candB - off))) (PreH38 : (((-(i + 1)) * 1000000000) <= ny)) (PreH39 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH40 : ((i + 1) <= (ny + off))) (PreH41 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH44 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
  ** (int64Array.full d (k + 1) dp)
|--
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (x = (Znth i prog (0 : Int))) ” &&
  “ (y = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= x) ” &&
  “ (x <= k) ” &&
  “ (1 <= y) ” &&
  “ (y <= k) ” &&
  “ (x ≠ y) ” &&
  “ (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))) ” &&
  “ (1 <= costA) ” &&
  “ (costA <= 1000000000) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= (off - costA)) ” &&
  “ ((off - costA) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + (off - costA))) ” &&
  “ ((mind + (off - costA)) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ ((Znth x dp (0 : Int)) < 4557430888798830399) ” &&
  “ (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) ” &&
  “ (ny = (candB - off)) ” &&
  “ (((-(i + 1)) * 1000000000) <= ny) ” &&
  “ ((ny + off) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= (ny + off)) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind) ” &&
  “ (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny)) ” &&
  “ (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind)) ” &&
  “ ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind)) ”
  &&  (((d + (y * sizeof(INT64)))) # Int64 |-> ((Znth y dp (0 : Int))))
  ** (int64Array.missing_i d y (0 : Int) (k + 1) dp)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x = y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH37 : (ny = (candB - off))) (PreH38 : (((-(i + 1)) * 1000000000) <= ny)) (PreH39 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH40 : ((i + 1) <= (ny + off))) (PreH41 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH44 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (ny < (Znth y dp (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (x = (Znth i prog (0 : Int))) ” &&
  “ (y = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= x) ” &&
  “ (x <= k) ” &&
  “ (1 <= y) ” &&
  “ (y <= k) ” &&
  “ (x = y) ” &&
  “ (costA = ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))) ” &&
  “ (1 <= costA) ” &&
  “ (costA <= 1000000000) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= (off - costA)) ” &&
  “ ((off - costA) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + (off - costA))) ” &&
  “ ((mind + (off - costA)) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (ny = (candB - off)) ” &&
  “ (((-(i + 1)) * 1000000000) <= ny) ” &&
  “ ((ny + off) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= (ny + off)) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind) ” &&
  “ (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny)) ” &&
  “ (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind)) ” &&
  “ ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind)) ”
  &&  (((d + (y * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i d y (0 : Int) (k + 1) dp)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x ≠ y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH37 : (ny = (candB - off))) (PreH38 : (((-(i + 1)) * 1000000000) <= ny)) (PreH39 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH40 : ((i + 1) <= (ny + off))) (PreH41 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH42 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH44 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (ny < (Znth y dp (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (x = (Znth i prog (0 : Int))) ” &&
  “ (y = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= x) ” &&
  “ (x <= k) ” &&
  “ (1 <= y) ” &&
  “ (y <= k) ” &&
  “ (x ≠ y) ” &&
  “ (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))) ” &&
  “ (1 <= costA) ” &&
  “ (costA <= 1000000000) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= (off - costA)) ” &&
  “ ((off - costA) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + (off - costA))) ” &&
  “ ((mind + (off - costA)) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ (candB = ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (ny = (candB - off)) ” &&
  “ (((-(i + 1)) * 1000000000) <= ny) ” &&
  “ ((ny + off) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= (ny + off)) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind) ” &&
  “ (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny)) ” &&
  “ (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind)) ” &&
  “ ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind)) ”
  &&  (((d + (y * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i d y (0 : Int) (k + 1) dp)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prog : (List Int)) (cold_costs : (List Int)) (hot_costs : (List Int)) (a : Int) (n : Int) (k : Int) (cold : Int) (hot : Int) (d : Int) (dp : (List Int)) (i : Int) (x : Int) (y : Int) (costA : Int) (off : Int) (mind : Int) (candB : Int) (ny : Int) ,
forall (PreH1 : (ny < (Znth y dp (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 300000)) (PreH6 : (n = ((@Zlength Int) (prog)))) (PreH7 : (k = ((@Zlength Int) (cold_costs)))) (PreH8 : (k = ((@Zlength Int) (hot_costs)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k)))) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : (x = (Znth i prog (0 : Int)))) (PreH14 : (y = (Znth (i - 1) prog (0 : Int)))) (PreH15 : (1 <= x)) (PreH16 : (x <= k)) (PreH17 : (1 <= y)) (PreH18 : (y <= k)) (PreH19 : (x ≠ y)) (PreH20 : (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) (PreH21 : (1 <= costA)) (PreH22 : (costA <= 1000000000)) (PreH23 : (((@Zlength Int) (dp)) = (k + 1))) (PreH24 : ((Znth (0 : Int) dp (0 : Int)) = (0 : Int))) (PreH25 : (i <= (off - costA))) (PreH26 : ((off - costA) <= (i * 1000000000))) (PreH27 : ((i + 1) <= off)) (PreH28 : (off <= ((i + 1) * 1000000000))) (PreH29 : (((-i) * 1000000000) <= mind)) (PreH30 : (mind <= (0 : Int))) (PreH31 : (i <= (mind + (off - costA)))) (PreH32 : ((mind + (off - costA)) <= (i * 1000000000))) (PreH33 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000)))))) (PreH34 : (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))))) (PreH35 : (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))))) (PreH36 : ((Znth x dp (0 : Int)) < 4557430888798830399)) (PreH37 : (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) (PreH38 : (ny = (candB - off))) (PreH39 : (((-(i + 1)) * 1000000000) <= ny)) (PreH40 : ((ny + off) <= ((i + 1) * 1000000000))) (PreH41 : ((i + 1) <= (ny + off))) (PreH42 : (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind)) (PreH43 : (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny))) (PreH44 : (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind))) (PreH45 : ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind))) ,
  (int64Array.full d (k + 1) dp)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))
|--
  “ (ny < (Znth y dp (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (prog))) ” &&
  “ (k = ((@Zlength Int) (cold_costs))) ” &&
  “ (k = ((@Zlength Int) (hot_costs))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q prog (0 : Int))) ∧ ((Znth q prog (0 : Int)) <= k))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((1 <= (Znth q hot_costs (0 : Int))) ∧ ((Znth q hot_costs (0 : Int)) <= (Znth q cold_costs (0 : Int)))) ∧ ((Znth q cold_costs (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (x = (Znth i prog (0 : Int))) ” &&
  “ (y = (Znth (i - 1) prog (0 : Int))) ” &&
  “ (1 <= x) ” &&
  “ (x <= k) ” &&
  “ (1 <= y) ” &&
  “ (y <= k) ” &&
  “ (x ≠ y) ” &&
  “ (costA = ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int)))) ” &&
  “ (1 <= costA) ” &&
  “ (costA <= 1000000000) ” &&
  “ (((@Zlength Int) (dp)) = (k + 1)) ” &&
  “ ((Znth (0 : Int) dp (0 : Int)) = (0 : Int)) ” &&
  “ (i <= (off - costA)) ” &&
  “ ((off - costA) <= (i * 1000000000)) ” &&
  “ ((i + 1) <= off) ” &&
  “ (off <= ((i + 1) * 1000000000)) ” &&
  “ (((-i) * 1000000000) <= mind) ” &&
  “ (mind <= (0 : Int)) ” &&
  “ (i <= (mind + (off - costA))) ” &&
  “ ((mind + (off - costA)) <= (i * 1000000000)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= k)) -> (((Znth q dp (0 : Int)) = 4557430888798830399) ∨ ((((-i) * 1000000000) <= (Znth q dp (0 : Int))) ∧ ((Znth q dp (0 : Int)) <= (i * 1000000000))))) ” &&
  “ (candB <= ((mind + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: cold_costs)) ((0 : Int))))) ” &&
  “ (((Znth x dp (0 : Int)) < 4557430888798830399) -> (candB <= (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int)))))) ” &&
  “ ((Znth x dp (0 : Int)) < 4557430888798830399) ” &&
  “ (candB = (((Znth x dp (0 : Int)) + (off - costA)) + ((@Znth Int) (x) (((0 : Int) :: hot_costs)) ((0 : Int))))) ” &&
  “ (ny = (candB - off)) ” &&
  “ (((-(i + 1)) * 1000000000) <= ny) ” &&
  “ ((ny + off) <= ((i + 1) * 1000000000)) ” &&
  “ ((i + 1) <= (ny + off)) ” &&
  “ (NormalizedScheduleState prog cold_costs hot_costs i dp (off - costA) mind) ” &&
  “ (((ny < (Znth y dp (0 : Int))) ∧ (ny < mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off ny)) ” &&
  “ (((ny < (Znth y dp (0 : Int))) ∧ (ny >= mind)) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) ((@replace_Znth Int) (y) (ny) (dp)) off mind)) ” &&
  “ ((ny >= (Znth y dp (0 : Int))) -> (NormalizedScheduleState prog cold_costs hot_costs (i + 1) dp off mind)) ”
  &&  (((d + (y * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i d y (0 : Int) (k + 1) dp)
  ** (intArray.full a n prog)
  ** (int64Array.full cold (k + 1) ((0 : Int) :: cold_costs))
  ** (int64Array.full hot (k + 1) ((0 : Int) :: hot_costs))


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
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_4 : solver_entail_wit_4_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_5 : solver_entail_wit_4_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_6 : solver_entail_wit_4_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_3 : solver_entail_wit_5_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_4 : solver_entail_wit_5_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_5 : solver_entail_wit_5_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_6 : solver_entail_wit_5_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_7 : solver_entail_wit_5_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_8 : solver_entail_wit_5_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_9 : solver_entail_wit_5_9 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_goal
