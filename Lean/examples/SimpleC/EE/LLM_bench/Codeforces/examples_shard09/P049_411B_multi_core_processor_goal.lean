import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_lib
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P049_411B_multi_core_processor_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n * m))) -> (((0 : Int) <= (Znth j ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth j ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Zlength Int) ((Znth i xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth i xrows __default))) = (Znth i ins __default))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "first" ) ) 105)
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.undef_full lock n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  (intArray.seg lock (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg lock (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  (intArray.seg lock (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg lock (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.seg lock (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.undef_seg lock i n)
  ** (intArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.seg lock (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.undef_seg lock i n)
  ** (intArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j)) (PreH16 : (DeadCellsThrough ins locks k j dead)) (PreH17 : (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (ucharArray.undef_full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j)) (PreH16 : (DeadCellsThrough ins locks k j dead)) (PreH17 : (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (ucharArray.undef_full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j)) (PreH16 : (DeadCellsThrough ins locks k j dead)) (PreH17 : (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (ucharArray.undef_full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j)) (PreH16 : (DeadCellsThrough ins locks k j dead)) (PreH17 : (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (ucharArray.undef_full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j)) (PreH16 : (DeadCellsThrough ins locks k j dead)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray.seg ( &( "first" ) ) 1 (c + 1) (((@repeat_Z Int) ((-1)) ((c - 1))) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "first" ) ) (c + 1) 105)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray.seg ( &( "first" ) ) 1 (c + 1) (((@repeat_Z Int) ((-1)) ((c - 1))) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "first" ) ) (c + 1) 105)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Int) ((-1)) ((c - 1))))
  ** (intArray.undef_seg ( &( "first" ) ) c 105)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Int) ((-1)) ((c - 1))))
  ** (intArray.undef_seg ( &( "first" ) ) c 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Int) ((-1)) ((c - 1))))
  ** (intArray.undef_seg ( &( "first" ) ) c 105)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH20 : (DirectLockScan ins locks (j + 1) i)) (PreH21 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** ((( &( "c" ) )) # Int |-> (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** ((( &( "c" ) )) # Int |-> (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** ((( &( "c" ) )) # Int |-> (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) ”
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** ((( &( "c" ) )) # Int |-> (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** ((( &( "c" ) )) # Int |-> (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_19_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** ((( &( "c" ) )) # Int |-> (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((INT_MIN) <= ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** ((( &( "c" ) )) # Int |-> (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** ((( &( "c" ) )) # Int |-> (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int)) < (0 : Int))) (PreH2 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH4 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH15 : (n = ((@Zlength (List Int)) (ins)))) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH17 : (((@Zlength (List Int)) (xrows)) = n)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH24 : (DirectLockScan ins locks (j + 1) i)) (PreH25 : (WriterCounts ins locks (j + 1) i k counts)) (PreH26 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.seg ( &( "first" ) ) 1 (k + 1) ((@replace_Znth Int) ((((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1)) (i) (firsts)))
  ** (intArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int)) < (0 : Int))) (PreH2 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH4 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH15 : (n = ((@Zlength (List Int)) (ins)))) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH17 : (((@Zlength (List Int)) (xrows)) = n)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH24 : (DirectLockScan ins locks (j + 1) i)) (PreH25 : (WriterCounts ins locks (j + 1) i k counts)) (PreH26 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.seg ( &( "first" ) ) 1 (k + 1) ((@replace_Znth Int) ((((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1)) (i) (firsts)))
  ** (intArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int)) >= (0 : Int))) (PreH2 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH4 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH15 : (n = ((@Zlength (List Int)) (ins)))) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH17 : (((@Zlength (List Int)) (xrows)) = n)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH24 : (DirectLockScan ins locks (j + 1) i)) (PreH25 : (WriterCounts ins locks (j + 1) i k counts)) (PreH26 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int)) >= (0 : Int))) (PreH2 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH4 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH15 : (n = ((@Zlength (List Int)) (ins)))) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH17 : (((@Zlength (List Int)) (xrows)) = n)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH24 : (DirectLockScan ins locks (j + 1) i)) (PreH25 : (WriterCounts ins locks (j + 1) i k counts)) (PreH26 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH20 : (DirectLockScan ins locks (j + 1) i)) (PreH21 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH20 : (DirectLockScan ins locks (j + 1) i)) (PreH21 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full lock n ((@replace_Znth Int) (i) ((j + 1)) (locks)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full lock n ((@replace_Znth Int) (i) ((j + 1)) (locks)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH19 : (DirectLockScan ins locks (j + 1) i)) (PreH20 : (WriterCounts ins locks (j + 1) i k counts)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (WriterCounts ins locks (j + 1) n k counts)) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ( &( "cell_locked" ) ) 105 ((@replace_Znth Int) (c) (1) (dead)))
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray.full lock n ((@replace_Znth Int) (i) ((j + 1)) (locks)))
  ** (intArray2.full x n 105 xrows)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray.full lock n ((@replace_Znth Int) (i) ((j + 1)) (locks)))
  ** (intArray2.full x n 105 xrows)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (2 <= (Znth c counts (0 : Int)))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (WriterCounts ins locks (j + 1) n k counts)) (PreH23 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH24 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (2 <= (Znth c counts (0 : Int)))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (WriterCounts ins locks (j + 1) n k counts)) (PreH23 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH24 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (WriterCounts ins locks (j + 1) n k counts)) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (WriterCounts ins locks (j + 1) n k counts)) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= k)) (PreH18 : (2 <= (Znth c counts (0 : Int)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (WriterCounts ins locks (j + 1) n k counts)) (PreH22 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH23 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= k)) (PreH18 : (2 <= (Znth c counts (0 : Int)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (WriterCounts ins locks (j + 1) n k counts)) (PreH22 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH23 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) < 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) < 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n * m))) -> (((0 : Int) <= (Znth j ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth j ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Zlength Int) ((Znth i xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth i xrows __default))) = (Znth i ins __default))))) ,
  (intArray.undef_full ( &( "first" ) ) 105)
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.undef_full lock n)
|--
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.seg lock (0 : Int) (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((0 : Int))))
  ** (intArray.undef_seg lock (0 : Int) n)
  ** (intArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n * m))) -> (((0 : Int) <= (Znth j ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth j ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Zlength Int) ((Znth i xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth i xrows __default))) = (Znth i ins __default))))) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n * m))) -> (((0 : Int) <= (Znth j ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth j ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Zlength Int) ((Znth i xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth i xrows __default))) = (Znth i ins __default))))) ,
  (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  (intArray.seg lock (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg lock (i + 1) n)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.seg lock (0 : Int) (i + 1) ((@repeat_Z Int) ((0 : Int)) ((i + 1))))
  ** (intArray.undef_seg lock (i + 1) n)
  ** (intArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1))))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.seg lock (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.undef_seg lock i n)
  ** (intArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  EX locks : (List Int), EX dead : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (LockTimesThrough ins locks (0 : Int)) ” &&
  “ (DeadCellsThrough ins locks k (0 : Int) dead) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  TT && emp 
|--
  “ (DeadCellsThrough ins ((@repeat_Z Int) ((0 : Int)) (i)) k (0 : Int) ((@repeat_Z Int) ((0 : Int)) (105))) ” &&
  “ (LockTimesThrough ins ((@repeat_Z Int) ((0 : Int)) (i)) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  (DeadCellsThrough ins ((@repeat_Z Int) ((0 : Int)) (i)) k (0 : Int) ((@repeat_Z Int) ((0 : Int)) (105)))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  (LockTimesThrough ins ((@repeat_Z Int) ((0 : Int)) (i)) (0 : Int))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (LockTimesThrough ins locks_2 j) ” &&
  “ (DeadCellsThrough ins locks_2 k j dead_2) ” &&
  “ (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT)))) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (ucharArray.undef_full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray.undef_full ( &( "writers" ) ) 105)
|--
  “ (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT)))) ”
  &&  (ucharArray.undef_full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray.undef_full ( &( "writers" ) ) 105)
|--
  “ (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT)))) ”

noncomputable def solver_entail_wit_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray.undef_full ( &( "writers" ) ) 105)
|--
  (ucharArray.undef_full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (retval : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) (PreH18 : (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) ,
  (ucharArray.full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT) * (k + 1)))))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (LockTimesThrough ins locks_2 j) ” &&
  “ (DeadCellsThrough ins locks_2 k j dead_2) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (retval : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) (PreH18 : (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) ,
  (ucharArray.full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT) * (k + 1)))))
|--
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
)

noncomputable def solver_entail_wit_5_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (retval : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) (PreH18 : (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) ,
  (ucharArray.full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT) * (k + 1)))))
|--
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j)) (PreH16 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (k + 1)) ” &&
  “ (LockTimesThrough ins locks_2 j) ” &&
  “ (DeadCellsThrough ins locks_2 k j dead_2) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 1 ((@repeat_Z Int) ((-1)) ((1 - 1))))
  ** (intArray.undef_seg ( &( "first" ) ) 1 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j)) (PreH16 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray.undef_full ( &( "first" ) ) 105)
|--
  “ (((@repeat_Z Int) ((-1)) ((1 - 1))) = (@List.nil Int)) ”
  &&  (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.undef_seg ( &( "first" ) ) 1 105)
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j)) (PreH16 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray.undef_full ( &( "first" ) ) 105)
|--
  “ (((@repeat_Z Int) ((-1)) ((1 - 1))) = (@List.nil Int)) ”

noncomputable def solver_entail_wit_6_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j)) (PreH16 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray.undef_full ( &( "first" ) ) 105)
|--
  (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.undef_seg ( &( "first" ) ) 1 105)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray.seg ( &( "first" ) ) 1 (c + 1) (((@repeat_Z Int) ((-1)) ((c - 1))) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "first" ) ) (c + 1) 105)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= (c + 1)) ” &&
  “ ((c + 1) <= (k + 1)) ” &&
  “ (LockTimesThrough ins locks_2 j) ” &&
  “ (DeadCellsThrough ins locks_2 k j dead_2) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (c + 1) ((@repeat_Z Int) ((-1)) (((c + 1) - 1))))
  ** (intArray.undef_seg ( &( "first" ) ) (c + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) ((c - 1))) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) (((c + 1) - 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  ((((@repeat_Z Int) ((-1)) ((c - 1))) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) (((c + 1) - 1))))

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Int) ((-1)) ((c - 1))))
  ** (intArray.undef_seg ( &( "first" ) ) c 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts : (List Int), EX firsts : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (DeadCellsBefore ins locks_2 k (j + 1) dead_2) ” &&
  “ (DirectLockScan ins locks_2 (j + 1) (0 : Int)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) (0 : Int) k counts) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Int) ((-1)) ((c - 1))))
|--
  EX firsts : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) (0 : Int)) ” &&
  “ (WriterCounts ins locks (j + 1) (0 : Int) k ((@repeat_Z Int) ((0 : Int)) ((k + 1)))) ”
  &&  (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
)

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((Znth i locks (0 : Int)) = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) i) ” &&
  “ (WriterCounts ins locks (j + 1) i k counts) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  TT && emp 
|--
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k) ” &&
  “ (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)

noncomputable def solver_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))

noncomputable def solver_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int)) < (0 : Int))) (PreH2 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH4 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH15 : (n = ((@Zlength (List Int)) (ins)))) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH17 : (((@Zlength (List Int)) (xrows)) = n)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH24 : (DirectLockScan ins locks (j + 1) i)) (PreH25 : (WriterCounts ins locks (j + 1) i k counts)) (PreH26 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.seg ( &( "first" ) ) 1 (k + 1) ((@replace_Znth Int) ((((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1)) (i) (firsts)))
  ** (intArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DeadCellsBefore ins locks_2 k (j + 1) dead_2) ” &&
  “ (DirectLockScan ins locks_2 (j + 1) (i + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) (i + 1) k counts_2) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int)) < (0 : Int))) (PreH2 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH4 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH15 : (n = ((@Zlength (List Int)) (ins)))) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH17 : (((@Zlength (List Int)) (xrows)) = n)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH24 : (DirectLockScan ins locks (j + 1) i)) (PreH25 : (WriterCounts ins locks (j + 1) i k counts)) (PreH26 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
|--
  EX counts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) (i + 1)) ” &&
  “ (WriterCounts ins locks (j + 1) (i + 1) k counts_2) ”
  &&  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
)

noncomputable def solver_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int)) >= (0 : Int))) (PreH2 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH4 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH15 : (n = ((@Zlength (List Int)) (ins)))) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH17 : (((@Zlength (List Int)) (xrows)) = n)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH24 : (DirectLockScan ins locks (j + 1) i)) (PreH25 : (WriterCounts ins locks (j + 1) i k counts)) (PreH26 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DeadCellsBefore ins locks_2 k (j + 1) dead_2) ” &&
  “ (DirectLockScan ins locks_2 (j + 1) (i + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) (i + 1) k counts_2) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int)) >= (0 : Int))) (PreH2 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH4 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH15 : (n = ((@Zlength (List Int)) (ins)))) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH17 : (((@Zlength (List Int)) (xrows)) = n)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH24 : (DirectLockScan ins locks (j + 1) i)) (PreH25 : (WriterCounts ins locks (j + 1) i k counts)) (PreH26 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
|--
  EX counts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) (i + 1)) ” &&
  “ (WriterCounts ins locks (j + 1) (i + 1) k counts_2) ”
  &&  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
)

noncomputable def solver_entail_wit_10_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH20 : (DirectLockScan ins locks (j + 1) i)) (PreH21 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (intArray.full lock n locks)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DeadCellsBefore ins locks_2 k (j + 1) dead_2) ” &&
  “ (DirectLockScan ins locks_2 (j + 1) (i + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) (i + 1) k counts_2) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH20 : (DirectLockScan ins locks (j + 1) i)) (PreH21 : (WriterCounts ins locks (j + 1) i k counts)) ,
  TT && emp 
|--
  “ (WriterCounts ins locks (j + 1) (i + 1) k counts) ” &&
  “ (DirectLockScan ins locks (j + 1) (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH20 : (DirectLockScan ins locks (j + 1) i)) (PreH21 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (WriterCounts ins locks (j + 1) (i + 1) k counts)

noncomputable def solver_entail_wit_10_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH20 : (DirectLockScan ins locks (j + 1) i)) (PreH21 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (DirectLockScan ins locks (j + 1) (i + 1))

noncomputable def solver_entail_wit_10_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DeadCellsBefore ins locks_2 k (j + 1) dead_2) ” &&
  “ (DirectLockScan ins locks_2 (j + 1) (i + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) (i + 1) k counts_2) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  TT && emp 
|--
  “ (WriterCounts ins locks (j + 1) (i + 1) k counts) ” &&
  “ (DirectLockScan ins locks (j + 1) (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (WriterCounts ins locks (j + 1) (i + 1) k counts)

noncomputable def solver_entail_wit_10_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (DirectLockScan ins locks (j + 1) (i + 1))

noncomputable def solver_entail_wit_10_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full lock n ((@replace_Znth Int) (i) ((j + 1)) (locks)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DeadCellsBefore ins locks_2 k (j + 1) dead_2) ” &&
  “ (DirectLockScan ins locks_2 (j + 1) (i + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) (i + 1) k counts_2) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (WriterCounts ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) (j + 1) (i + 1) k counts) ” &&
  “ (DirectLockScan ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) (j + 1) (i + 1)) ” &&
  “ (DeadCellsBefore ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) k (j + 1) dead) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) ≠ (0 : Int))) ,
  (WriterCounts ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) (j + 1) (i + 1) k counts)

noncomputable def solver_entail_wit_10_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) ≠ (0 : Int))) ,
  (DirectLockScan ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) (j + 1) (i + 1))

noncomputable def solver_entail_wit_10_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) ≠ (0 : Int))) ,
  (DeadCellsBefore ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) k (j + 1) dead)

noncomputable def solver_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH19 : (DirectLockScan ins locks (j + 1) i)) (PreH20 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (k + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) n k counts_2) ” &&
  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1) 1 dead_2) ” &&
  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1) 1 (0 : Int)) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH19 : (DirectLockScan ins locks (j + 1) i)) (PreH20 : (WriterCounts ins locks (j + 1) i k counts)) ,
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1) 1 (0 : Int)) ” &&
  “ (CellMarksPrefix ins locks counts k (j + 1) 1 dead) ” &&
  “ (WriterCounts ins locks (j + 1) n k counts) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH19 : (DirectLockScan ins locks (j + 1) i)) (PreH20 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (CollisionClosurePrefix ins locks counts (j + 1) 1 (0 : Int))

noncomputable def solver_entail_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH19 : (DirectLockScan ins locks (j + 1) i)) (PreH20 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (CellMarksPrefix ins locks counts k (j + 1) 1 dead)

noncomputable def solver_entail_wit_11_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH19 : (DirectLockScan ins locks (j + 1) i)) (PreH20 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (WriterCounts ins locks (j + 1) n k counts)

noncomputable def solver_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (intArray.full ( &( "cell_locked" ) ) 105 ((@replace_Znth Int) (c) (1) (dead)))
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= c) ” &&
  “ (c <= k) ” &&
  “ (2 <= (Znth c counts_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (WriterCounts ins locks_2 (j + 1) n k counts_2) ” &&
  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1) (c + 1) dead_2) ” &&
  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1) c (0 : Int)) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  TT && emp 
|--
  “ (CellMarksPrefix ins locks counts k (j + 1) (c + 1) ((@replace_Znth Int) (c) (1) (dead))) ” &&
  “ (2 <= (Znth c counts (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (CellMarksPrefix ins locks counts k (j + 1) (c + 1) ((@replace_Znth Int) (c) (1) (dead)))

noncomputable def solver_entail_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (2 <= (Znth c counts (0 : Int)))

noncomputable def solver_entail_wit_13_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray.full lock n ((@replace_Znth Int) (i) ((j + 1)) (locks)))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= c) ” &&
  “ (c <= k) ” &&
  “ (2 <= (Znth c counts_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (WriterCounts ins locks_2 (j + 1) n k counts_2) ” &&
  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1) (c + 1) dead_2) ” &&
  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1) c (i + 1)) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  TT && emp 
|--
  “ (CollisionClosurePrefix ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) counts (j + 1) c (i + 1)) ” &&
  “ (CellMarksPrefix ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) counts k (j + 1) (c + 1) dead) ” &&
  “ (WriterCounts ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) (j + 1) n k counts) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (CollisionClosurePrefix ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) counts (j + 1) c (i + 1))

noncomputable def solver_entail_wit_13_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (CellMarksPrefix ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) counts k (j + 1) (c + 1) dead)

noncomputable def solver_entail_wit_13_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (WriterCounts ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) (j + 1) n k counts)

noncomputable def solver_entail_wit_13_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (2 <= (Znth c counts (0 : Int)))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (WriterCounts ins locks (j + 1) n k counts)) (PreH23 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH24 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray.full lock n locks)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= c) ” &&
  “ (c <= k) ” &&
  “ (2 <= (Znth c counts_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (WriterCounts ins locks_2 (j + 1) n k counts_2) ” &&
  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1) (c + 1) dead_2) ” &&
  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1) c (i + 1)) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (2 <= (Znth c counts (0 : Int)))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (WriterCounts ins locks (j + 1) n k counts)) (PreH23 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH24 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1) c (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (2 <= (Znth c counts (0 : Int)))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (WriterCounts ins locks (j + 1) n k counts)) (PreH23 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH24 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (CollisionClosurePrefix ins locks counts (j + 1) c (i + 1))

noncomputable def solver_entail_wit_13_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= c) ” &&
  “ (c <= k) ” &&
  “ (2 <= (Znth c counts_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (WriterCounts ins locks_2 (j + 1) n k counts_2) ” &&
  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1) (c + 1) dead_2) ” &&
  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1) c (i + 1)) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1) c (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (CollisionClosurePrefix ins locks counts (j + 1) c (i + 1))

noncomputable def solver_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (WriterCounts ins locks (j + 1) n k counts)) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= m) ” &&
  “ (LockTimesThrough ins locks_2 (j + 1)) ” &&
  “ (DeadCellsThrough ins locks_2 k (j + 1) dead_2) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (WriterCounts ins locks (j + 1) n k counts)) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (DeadCellsThrough ins locks k (j + 1) dead) ” &&
  “ (LockTimesThrough ins locks (j + 1)) ”
  &&  (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
)

noncomputable def solver_entail_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (WriterCounts ins locks (j + 1) n k counts)) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (DeadCellsThrough ins locks k (j + 1) dead) ”

noncomputable def solver_entail_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (WriterCounts ins locks (j + 1) n k counts)) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (LockTimesThrough ins locks (j + 1)) ”

noncomputable def solver_entail_wit_14_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (WriterCounts ins locks (j + 1) n k counts)) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)

noncomputable def solver_entail_wit_15_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= k)) (PreH18 : (2 <= (Znth c counts (0 : Int)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (WriterCounts ins locks (j + 1) n k counts)) (PreH22 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH23 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= (c + 1)) ” &&
  “ ((c + 1) <= (k + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) n k counts_2) ” &&
  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1) (c + 1) dead_2) ” &&
  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1) (c + 1) (0 : Int)) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= k)) (PreH18 : (2 <= (Znth c counts (0 : Int)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (WriterCounts ins locks (j + 1) n k counts)) (PreH22 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH23 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1) (c + 1) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_15_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= k)) (PreH18 : (2 <= (Znth c counts (0 : Int)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (WriterCounts ins locks (j + 1) n k counts)) (PreH22 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH23 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (CollisionClosurePrefix ins locks counts (j + 1) (c + 1) (0 : Int))

noncomputable def solver_entail_wit_15_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) < 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= (c + 1)) ” &&
  “ ((c + 1) <= (k + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) n k counts_2) ” &&
  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1) (c + 1) dead_2) ” &&
  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1) (c + 1) (0 : Int)) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks_2)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) < 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1) (c + 1) (0 : Int)) ” &&
  “ (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead) ”
  &&  emp
)

noncomputable def solver_entail_wit_15_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) < 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (CollisionClosurePrefix ins locks counts (j + 1) (c + 1) (0 : Int))

noncomputable def solver_entail_wit_15_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) < 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
|--
  EX out : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_lib.Spec  k ins out) ” &&
  “ (((@Zlength Int) (out)) = n) ”
  &&  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n out)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) ,
  TT && emp 
|--
  “ (((@Zlength Int) (locks)) = n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_lib.Spec  k ins locks) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) ,
  (((@Zlength Int) (locks)) = n)

noncomputable def solver_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_lib.Spec  k ins locks)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.seg lock (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.undef_seg lock i n)
  ** (intArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ”
  &&  (((lock + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg lock (i + 1) n)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.seg lock (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (intArray.undef_full ( &( "writers" ) ) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j)) (PreH16 : (DeadCellsThrough ins locks k j dead)) (PreH17 : (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (ucharArray.undef_full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)
|--
  “ ((0 : Int) <= (sizeof(INT) * (k + 1))) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (LockTimesThrough ins locks j) ” &&
  “ (DeadCellsThrough ins locks k j dead) ” &&
  “ (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT)))) ”
  &&  (ucharArray.undef_full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)))
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_full ( &( "first" ) ) 105)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Int) ((-1)) ((c - 1))))
  ** (intArray.undef_seg ( &( "first" ) ) c 105)
|--
  “ (c <= k) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= c) ” &&
  “ (c <= (k + 1)) ” &&
  “ (LockTimesThrough ins locks j) ” &&
  “ (DeadCellsThrough ins locks k j dead) ”
  &&  (((( &( "first" ) ) + (c * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "first" ) ) (c + 1) 105)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Int) ((-1)) ((c - 1))))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH19 : (DirectLockScan ins locks (j + 1) i)) (PreH20 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) i) ” &&
  “ (WriterCounts ins locks (j + 1) i k counts) ”
  &&  (((lock + (i * sizeof(INT)))) # Int |-> ((Znth i locks (0 : Int))))
  ** (intArray.missing_i lock i (0 : Int) n locks)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH20 : (DirectLockScan ins locks (j + 1) i)) (PreH21 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (intArray.full lock n locks)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((Znth i locks (0 : Int)) = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) i) ” &&
  “ (WriterCounts ins locks (j + 1) i k counts) ”
  &&  ((((x + (i * (sizeof(INT) * 105))) + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))))
  ** (intArray.missing_i (x + (i * (sizeof(INT) * 105))) j (0 : Int) 105 (Znth i xrows __default))
  ** (intArray2.missing_i x i (0 : Int) n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((Znth i locks (0 : Int)) = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) i) ” &&
  “ (WriterCounts ins locks (j + 1) i k counts) ”
  &&  ((((x + (i * (sizeof(INT) * 105))) + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))))
  ** (intArray.missing_i (x + (i * (sizeof(INT) * 105))) j (0 : Int) 105 (Znth i xrows __default))
  ** (intArray2.missing_i x i (0 : Int) n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((Znth i locks (0 : Int)) = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) i) ” &&
  “ (WriterCounts ins locks (j + 1) i k counts) ”
  &&  (((( &( "cell_locked" ) ) + (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) * sizeof(INT)))) # Int |-> ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int))))
  ** (intArray.missing_i ( &( "cell_locked" ) ) ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) (0 : Int) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((Znth i locks (0 : Int)) = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) i) ” &&
  “ (WriterCounts ins locks (j + 1) i k counts) ” &&
  “ ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) ≠ (0 : Int)) ”
  &&  (((lock + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i lock i (0 : Int) n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((Znth i locks (0 : Int)) = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) i) ” &&
  “ (WriterCounts ins locks (j + 1) i k counts) ” &&
  “ ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "writers" ) ) + (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) * sizeof(INT)))) # Int |-> ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int))))
  ** (intArray.missing_i ( &( "writers" ) ) ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) (0 : Int) (k + 1) counts)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((Znth i locks (0 : Int)) = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) i) ” &&
  “ (WriterCounts ins locks (j + 1) i k counts) ” &&
  “ ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "writers" ) ) + (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "writers" ) ) ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) (0 : Int) (k + 1) counts)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((Znth i locks (0 : Int)) = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) i) ” &&
  “ (WriterCounts ins locks (j + 1) i k counts) ” &&
  “ ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "first" ) ) + (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) * sizeof(INT)))) # Int |-> ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int))))
  ** (intArray.missing_i ( &( "first" ) ) ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) 1 (k + 1) firsts)
  ** (intArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int)) < (0 : Int))) (PreH2 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH4 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH15 : (n = ((@Zlength (List Int)) (ins)))) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH17 : (((@Zlength (List Int)) (xrows)) = n)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH24 : (DirectLockScan ins locks (j + 1) i)) (PreH25 : (WriterCounts ins locks (j + 1) i k counts)) (PreH26 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int)) < (0 : Int)) ” &&
  “ (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((Znth i locks (0 : Int)) = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) i) ” &&
  “ (WriterCounts ins locks (j + 1) i k counts) ” &&
  “ ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "first" ) ) + (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "first" ) ) ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) 1 (k + 1) firsts)
  ** (intArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (WriterCounts ins locks (j + 1) n k counts)) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (c <= k) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= c) ” &&
  “ (c <= (k + 1)) ” &&
  “ (WriterCounts ins locks (j + 1) n k counts) ” &&
  “ (CellMarksPrefix ins locks counts k (j + 1) c dead) ” &&
  “ (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int)) ”
  &&  (((( &( "writers" ) ) + (c * sizeof(INT)))) # Int |-> ((Znth (c - (0 : Int)) counts (0 : Int))))
  ** (intArray.missing_i ( &( "writers" ) ) c (0 : Int) (k + 1) counts)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((Znth (c - (0 : Int)) counts (0 : Int)) >= 2) ” &&
  “ (c <= k) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= c) ” &&
  “ (c <= (k + 1)) ” &&
  “ (WriterCounts ins locks (j + 1) n k counts) ” &&
  “ (CellMarksPrefix ins locks counts k (j + 1) c dead) ” &&
  “ (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int)) ”
  &&  (((( &( "cell_locked" ) ) + (c * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "cell_locked" ) ) c (0 : Int) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= k)) (PreH18 : (2 <= (Znth c counts (0 : Int)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (WriterCounts ins locks (j + 1) n k counts)) (PreH22 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH23 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= c) ” &&
  “ (c <= k) ” &&
  “ (2 <= (Znth c counts (0 : Int))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (WriterCounts ins locks (j + 1) n k counts) ” &&
  “ (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead) ” &&
  “ (CollisionClosurePrefix ins locks counts (j + 1) c i) ”
  &&  (((lock + (i * sizeof(INT)))) # Int |-> ((Znth i locks (0 : Int))))
  ** (intArray.missing_i lock i (0 : Int) n locks)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (2 <= (Znth c counts (0 : Int)))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (WriterCounts ins locks (j + 1) n k counts)) (PreH23 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH24 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray.full lock n locks)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ ((Znth i locks (0 : Int)) = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= c) ” &&
  “ (c <= k) ” &&
  “ (2 <= (Znth c counts (0 : Int))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (WriterCounts ins locks (j + 1) n k counts) ” &&
  “ (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead) ” &&
  “ (CollisionClosurePrefix ins locks counts (j + 1) c i) ”
  &&  ((((x + (i * (sizeof(INT) * 105))) + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))))
  ** (intArray.missing_i (x + (i * (sizeof(INT) * 105))) j (0 : Int) 105 (Znth i xrows __default))
  ** (intArray2.missing_i x i (0 : Int) n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (intArray2.full x n 105 xrows)
  ** (intArray.full lock n locks)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = c) ” &&
  “ ((Znth i locks (0 : Int)) = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= c) ” &&
  “ (c <= k) ” &&
  “ (2 <= (Znth c counts (0 : Int))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (WriterCounts ins locks (j + 1) n k counts) ” &&
  “ (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead) ” &&
  “ (CollisionClosurePrefix ins locks counts (j + 1) c i) ”
  &&  (((lock + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i lock i (0 : Int) n locks)
  ** (intArray2.full x n 105 xrows)
  ** (intArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (intArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (intArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (intArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (intArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (intArray.undef_seg ( &( "first" ) ) (k + 1) 105)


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
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_4 : solver_entail_wit_10_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_5 : solver_entail_wit_10_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_11 : solver_entail_wit_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_12 : solver_entail_wit_12 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_3 : solver_entail_wit_13_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_14 : solver_entail_wit_14 (programVariables := programVariables)
  proof_of_solver_entail_wit_15_1 : solver_entail_wit_15_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_15_2 : solver_entail_wit_15_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal
