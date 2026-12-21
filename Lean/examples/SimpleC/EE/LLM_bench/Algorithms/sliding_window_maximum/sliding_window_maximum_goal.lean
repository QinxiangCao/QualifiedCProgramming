import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program
import SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance sliding_window_maximum_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def maxSlidingWindow_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "z" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "q" ) ) 100000)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxSlidingWindow_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
  ** (intArray.seg ( &( "q" ) ) (0 : Int) z q_init)
  ** (intArray.undef_seg ( &( "q" ) ) z n)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxSlidingWindow_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  (intArray.seg ( &( "q" ) ) (0 : Int) (z + 1) (q_init ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "q" ) ) (z + 1) n)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((z + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (z + 1)) ”

noncomputable def maxSlidingWindow_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  (intArray.seg ( &( "q" ) ) (0 : Int) (z + 1) (q_init ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "q" ) ) (z + 1) n)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSlidingWindow_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  ((( &( "head" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
  ** (intArray.seg ( &( "q" ) ) (0 : Int) z q_init)
  ** (intArray.undef_seg ( &( "q" ) ) z n)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxSlidingWindow_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  ((( &( "tail" ) )) # Int |->_)
  ** ((( &( "head" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
  ** (intArray.seg ( &( "q" ) ) (0 : Int) z q_init)
  ** (intArray.undef_seg ( &( "q" ) ) z n)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxSlidingWindow_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  ((( &( "out_idx" ) )) # Int |->_)
  ** ((( &( "tail" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "head" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
  ** (intArray.seg ( &( "q" ) ) (0 : Int) z q_init)
  ** (intArray.undef_seg ( &( "q" ) ) z n)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxSlidingWindow_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "out_idx" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "tail" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "head" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
  ** (intArray.seg ( &( "q" ) ) (0 : Int) z q_init)
  ** (intArray.undef_seg ( &( "q" ) ) z n)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxSlidingWindow_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head < tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full ( &( "q" ) ) n q_l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((i - k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - k)) ”

noncomputable def maxSlidingWindow_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth head q_l (0 : Int)) <= (i - k))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full ( &( "q" ) ) n q_l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((head + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (head + 1)) ”

noncomputable def maxSlidingWindow_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth head q_l (0 : Int)) <= (i - k))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full ( &( "q" ) ) n q_l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSlidingWindow_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head < tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueuePendingState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((tail - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (tail - 1)) ”

noncomputable def maxSlidingWindow_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head < tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueuePendingState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSlidingWindow_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) <= (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (intArray.full nums n l)
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((tail - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (tail - 1)) ”

noncomputable def maxSlidingWindow_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) <= (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (intArray.full nums n l)
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSlidingWindow_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueuePendingState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (intArray.full ( &( "q" ) ) n ((@replace_Znth Int) (tail) (i) (q_l)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((tail + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (tail + 1)) ”

noncomputable def maxSlidingWindow_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueuePendingState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (intArray.full ( &( "q" ) ) n ((@replace_Znth Int) (tail) (i) (q_l)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSlidingWindow_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) > (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (intArray.full ( &( "q" ) ) n ((@replace_Znth Int) (tail) (i) (q_l)))
  ** (intArray.full nums n l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((tail + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (tail + 1)) ”

noncomputable def maxSlidingWindow_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) > (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (intArray.full ( &( "q" ) ) n ((@replace_Znth Int) (tail) (i) (q_l)))
  ** (intArray.full nums n l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSlidingWindow_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (((@Zlength Int) (q_l)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1))) (PreH11 : ((0 : Int) <= out_idx)) (PreH12 : (out_idx <= ((n - k) + 1))) (PreH13 : ((i < k) -> (out_idx = (0 : Int)))) (PreH14 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH17 : (((@Zlength Int) (out_l)) = out_idx)) (PreH18 : (SWMOutputPrefix l k out_idx out_l)) (PreH19 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH21 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((k - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k - 1)) ”

noncomputable def maxSlidingWindow_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (((@Zlength Int) (q_l)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1))) (PreH11 : ((0 : Int) <= out_idx)) (PreH12 : (out_idx <= ((n - k) + 1))) (PreH13 : ((i < k) -> (out_idx = (0 : Int)))) (PreH14 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH17 : (((@Zlength Int) (out_l)) = out_idx)) (PreH18 : (SWMOutputPrefix l k out_idx out_l)) (PreH19 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH21 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSlidingWindow_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (((@Zlength Int) (q_l)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1))) (PreH11 : (head < n)) (PreH12 : ((0 : Int) <= (Znth head q_l (0 : Int)))) (PreH13 : ((Znth head q_l (0 : Int)) < n)) (PreH14 : (out_idx = ((i - k) + 1))) (PreH15 : ((0 : Int) <= out_idx)) (PreH16 : (out_idx < ((n - k) + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l (0 : Int)) l (0 : Int)))) ,
  (intArray.seg out (0 : Int) (out_idx + 1) (out_l ++ ((Znth (Znth head q_l (0 : Int)) l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg out (out_idx + 1) ((n - k) + 1))
  ** (intArray.full nums n l)
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((out_idx + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (out_idx + 1)) ”

noncomputable def maxSlidingWindow_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (((@Zlength Int) (q_l)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1))) (PreH11 : (head < n)) (PreH12 : ((0 : Int) <= (Znth head q_l (0 : Int)))) (PreH13 : ((Znth head q_l (0 : Int)) < n)) (PreH14 : (out_idx = ((i - k) + 1))) (PreH15 : ((0 : Int) <= out_idx)) (PreH16 : (out_idx < ((n - k) + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l (0 : Int)) l (0 : Int)))) ,
  (intArray.seg out (0 : Int) (out_idx + 1) (out_l ++ ((Znth (Znth head q_l (0 : Int)) l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg out (out_idx + 1) ((n - k) + 1))
  ** (intArray.full nums n l)
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSlidingWindow_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (((@Zlength Int) (q_l)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= head)) (PreH9 : (head <= tail)) (PreH10 : (tail <= (i + 1))) (PreH11 : ((0 : Int) <= out_idx)) (PreH12 : (out_idx <= ((n - k) + 1))) (PreH13 : (((i + 1) < k) -> (out_idx = (0 : Int)))) (PreH14 : ((k <= (i + 1)) -> (out_idx = (((i + 1) - k) + 1)))) (PreH15 : ((k <= (i + 1)) -> (head < tail))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def maxSlidingWindow_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (((@Zlength Int) (q_l)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= head)) (PreH9 : (head <= tail)) (PreH10 : (tail <= (i + 1))) (PreH11 : ((0 : Int) <= out_idx)) (PreH12 : (out_idx <= ((n - k) + 1))) (PreH13 : (((i + 1) < k) -> (out_idx = (0 : Int)))) (PreH14 : ((k <= (i + 1)) -> (out_idx = (((i + 1) - k) + 1)))) (PreH15 : ((k <= (i + 1)) -> (head < tail))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** ((( &( "out_idx" ) )) # Int |-> (out_idx))
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSlidingWindow_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "q" ) ) 100000)
  ** (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
|--
  EX q_init : (List Int),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (q_init)) = (0 : Int)) ”
  &&  (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
  ** (intArray.seg ( &( "q" ) ) (0 : Int) (0 : Int) q_init)
  ** (intArray.undef_seg ( &( "q" ) ) (0 : Int) n)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
) ∨
(
forall (l : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "q" ) ) 100000)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  (intArray.undef_seg ( &( "q" ) ) (0 : Int) n)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
)

noncomputable def maxSlidingWindow_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "q" ) ) 100000)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”

noncomputable def maxSlidingWindow_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "q" ) ) 100000)
|--
  (intArray.undef_seg ( &( "q" ) ) (0 : Int) n)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)

noncomputable def maxSlidingWindow_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  (intArray.seg ( &( "q" ) ) (0 : Int) (z + 1) (q_init ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "q" ) ) (z + 1) n)
  ** (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  EX q_init_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ ((0 : Int) <= (z + 1)) ” &&
  “ ((z + 1) <= n) ” &&
  “ (((@Zlength Int) (q_init_2)) = (z + 1)) ”
  &&  (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
  ** (intArray.seg ( &( "q" ) ) (0 : Int) (z + 1) q_init_2)
  ** (intArray.undef_seg ( &( "q" ) ) (z + 1) n)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
) ∨
(
forall (l : (List Int)) (n : Int) (k : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  TT && emp 
|--
  “ (((@Zlength Int) ((q_init ++ ((0 : Int) :: (@List.nil Int))))) = (z + 1)) ”
  &&  emp
)

noncomputable def maxSlidingWindow_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  (((@Zlength Int) ((q_init ++ ((0 : Int) :: (@List.nil Int))))) = (z + 1))

noncomputable def maxSlidingWindow_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
  ** (intArray.seg ( &( "q" ) ) (0 : Int) z q_init)
  ** (intArray.undef_seg ( &( "q" ) ) z n)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  EX out_l : (List Int), EX q_l : (List Int),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((n - k) + 1)) ” &&
  “ (((0 : Int) < k) -> ((0 : Int) = (0 : Int))) ” &&
  “ ((k <= (0 : Int)) -> ((0 : Int) = (((0 : Int) - k) + 1))) ” &&
  “ ((k <= (0 : Int)) -> ((0 : Int) < (0 : Int))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l)) = (0 : Int)) ” &&
  “ (SWMOutputPrefix l k (0 : Int) out_l) ” &&
  “ (SWMQueueState l q_l (0 : Int) (0 : Int) (0 : Int) k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (q_l))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) ((0 : Int)) ((0 : Int)) (q_l))) ”
  &&  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) (0 : Int) out_l)
  ** (intArray.undef_seg out (0 : Int) ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
) ∨
(
forall (l : (List Int)) (n : Int) (k : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) ((0 : Int)) ((0 : Int)) (q_init))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (q_init))) ” &&
  “ (SWMQueueState l q_init (0 : Int) (0 : Int) (0 : Int) k) ” &&
  “ (SWMOutputPrefix l k (0 : Int) (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def maxSlidingWindow_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) ((0 : Int)) ((0 : Int)) (q_init)))

noncomputable def maxSlidingWindow_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (q_init)))

noncomputable def maxSlidingWindow_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  (SWMQueueState l q_init (0 : Int) (0 : Int) (0 : Int) k)

noncomputable def maxSlidingWindow_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  (SWMOutputPrefix l k (0 : Int) (@List.nil Int))

noncomputable def maxSlidingWindow_entail_wit_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def maxSlidingWindow_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((k <= i) -> (head < tail))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  EX out_l_2 : (List Int), EX q_l_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= i) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ ((i < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= i) -> (out_idx = ((i - k) + 1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l_2)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l_2) ” &&
  “ (SWMQueueDropLoopState l q_l_2 head tail i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l_2))) ”
  &&  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l_2)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l_2)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
) ∨
(
forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((k <= i) -> (head < tail))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  TT && emp 
|--
  “ (SWMQueueDropLoopState l q_l head tail i k) ”
  &&  emp
)

noncomputable def maxSlidingWindow_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((k <= i) -> (head < tail))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (SWMQueueDropLoopState l q_l head tail i k)

noncomputable def maxSlidingWindow_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth head q_l (0 : Int)) <= (i - k))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  EX out_l_2 : (List Int), EX q_l_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (head + 1)) ” &&
  “ ((head + 1) <= tail) ” &&
  “ (tail <= i) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ ((i < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= i) -> (out_idx = ((i - k) + 1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l_2)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l_2) ” &&
  “ (SWMQueueDropLoopState l q_l_2 (head + 1) tail i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((head + 1)) (tail) (q_l_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) ((head + 1)) (tail) (q_l_2))) ”
  &&  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l_2)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l_2)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
) ∨
(
forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth head q_l (0 : Int)) <= (i - k))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) ((head + 1)) (tail) (q_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((head + 1)) (tail) (q_l))) ” &&
  “ (SWMQueueDropLoopState l q_l (head + 1) tail i k) ”
  &&  emp
)

noncomputable def maxSlidingWindow_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth head q_l (0 : Int)) <= (i - k))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) ((head + 1)) (tail) (q_l)))

noncomputable def maxSlidingWindow_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth head q_l (0 : Int)) <= (i - k))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((head + 1)) (tail) (q_l)))

noncomputable def maxSlidingWindow_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth head q_l (0 : Int)) <= (i - k))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (SWMQueueDropLoopState l q_l (head + 1) tail i k)

noncomputable def maxSlidingWindow_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  EX out_l_2 : (List Int), EX q_l_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= i) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ ((i < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= i) -> (out_idx = ((i - k) + 1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l_2)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l_2) ” &&
  “ (SWMQueuePendingState l q_l_2 head tail i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l_2))) ” &&
  “ ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l_2 (0 : Int)))) ∧ ((Znth (tail - 1) q_l_2 (0 : Int)) < n))) ”
  &&  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l_2)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l_2)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
) ∨
(
forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  TT && emp 
|--
  “ (SWMQueuePendingState l q_l head tail i k) ”
  &&  emp
)

noncomputable def maxSlidingWindow_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (SWMQueuePendingState l q_l head tail i k)

noncomputable def maxSlidingWindow_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth head q_l (0 : Int)) > (i - k))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  EX out_l_2 : (List Int), EX q_l_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= i) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ ((i < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= i) -> (out_idx = ((i - k) + 1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l_2)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l_2) ” &&
  “ (SWMQueuePendingState l q_l_2 head tail i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l_2))) ” &&
  “ ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l_2 (0 : Int)))) ∧ ((Znth (tail - 1) q_l_2 (0 : Int)) < n))) ”
  &&  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l_2)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l_2)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
) ∨
(
forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth head q_l (0 : Int)) > (i - k))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  TT && emp 
|--
  “ ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n))) ” &&
  “ (SWMQueuePendingState l q_l head tail i k) ”
  &&  emp
)

noncomputable def maxSlidingWindow_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth head q_l (0 : Int)) > (i - k))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))

noncomputable def maxSlidingWindow_entail_wit_6_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth head q_l (0 : Int)) > (i - k))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (SWMQueuePendingState l q_l head tail i k)

noncomputable def maxSlidingWindow_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) <= (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (intArray.full nums n l)
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  EX out_l_2 : (List Int), EX q_l_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= (tail - 1)) ” &&
  “ ((tail - 1) <= i) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ ((i < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= i) -> (out_idx = ((i - k) + 1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l_2)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l_2) ” &&
  “ (SWMQueuePendingState l q_l_2 head (tail - 1) i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) ((tail - 1)) (q_l_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) ((tail - 1)) (q_l_2))) ” &&
  “ ((head < (tail - 1)) -> (((((0 : Int) <= ((tail - 1) - 1)) ∧ (((tail - 1) - 1) < n)) ∧ ((0 : Int) <= (Znth ((tail - 1) - 1) q_l_2 (0 : Int)))) ∧ ((Znth ((tail - 1) - 1) q_l_2 (0 : Int)) < n))) ”
  &&  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l_2)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l_2)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
) ∨
(
forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) <= (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  TT && emp 
|--
  “ ((head < (tail - 1)) -> (((((0 : Int) <= ((tail - 1) - 1)) ∧ (((tail - 1) - 1) < n)) ∧ ((0 : Int) <= (Znth ((tail - 1) - 1) q_l (0 : Int)))) ∧ ((Znth ((tail - 1) - 1) q_l (0 : Int)) < n))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) ((tail - 1)) (q_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) ((tail - 1)) (q_l))) ” &&
  “ (SWMQueuePendingState l q_l head (tail - 1) i k) ”
  &&  emp
)

noncomputable def maxSlidingWindow_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) <= (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  ((head < (tail - 1)) -> (((((0 : Int) <= ((tail - 1) - 1)) ∧ (((tail - 1) - 1) < n)) ∧ ((0 : Int) <= (Znth ((tail - 1) - 1) q_l (0 : Int)))) ∧ ((Znth ((tail - 1) - 1) q_l (0 : Int)) < n)))

noncomputable def maxSlidingWindow_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) <= (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) ((tail - 1)) (q_l)))

noncomputable def maxSlidingWindow_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) <= (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) ((tail - 1)) (q_l)))

noncomputable def maxSlidingWindow_entail_wit_7_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) <= (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (SWMQueuePendingState l q_l head (tail - 1) i k)

noncomputable def maxSlidingWindow_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueuePendingState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (intArray.full ( &( "q" ) ) n ((@replace_Znth Int) (tail) (i) (q_l)))
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  EX out_l_2 : (List Int), EX q_l_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head < (tail + 1)) ” &&
  “ ((tail + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ ((i < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= i) -> (out_idx = ((i - k) + 1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l_2)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l_2) ” &&
  “ (SWMQueueState l q_l_2 head (tail + 1) (i + 1) k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) ((tail + 1)) (q_l_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) ((tail + 1)) (q_l_2))) ”
  &&  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l_2)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l_2)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
) ∨
(
forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueuePendingState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (i) (q_l))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (i) (q_l))))) ” &&
  “ (SWMQueueState l ((@replace_Znth Int) (tail) (i) (q_l)) head (tail + 1) (i + 1) k) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (tail) (i) (q_l)))) = n) ”
  &&  emp
)

noncomputable def maxSlidingWindow_entail_wit_8_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueuePendingState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (i) (q_l)))))

noncomputable def maxSlidingWindow_entail_wit_8_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueuePendingState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (i) (q_l)))))

noncomputable def maxSlidingWindow_entail_wit_8_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueuePendingState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (SWMQueueState l ((@replace_Znth Int) (tail) (i) (q_l)) head (tail + 1) (i + 1) k)

noncomputable def maxSlidingWindow_entail_wit_8_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueuePendingState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (tail) (i) (q_l)))) = n)

noncomputable def maxSlidingWindow_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) > (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (intArray.full ( &( "q" ) ) n ((@replace_Znth Int) (tail) (i) (q_l)))
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  EX out_l_2 : (List Int), EX q_l_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head < (tail + 1)) ” &&
  “ ((tail + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ ((i < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= i) -> (out_idx = ((i - k) + 1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l_2)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l_2) ” &&
  “ (SWMQueueState l q_l_2 head (tail + 1) (i + 1) k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) ((tail + 1)) (q_l_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) ((tail + 1)) (q_l_2))) ”
  &&  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l_2)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l_2)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
) ∨
(
forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) > (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (i) (q_l))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (i) (q_l))))) ” &&
  “ (SWMQueueState l ((@replace_Znth Int) (tail) (i) (q_l)) head (tail + 1) (i + 1) k) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (tail) (i) (q_l)))) = n) ”
  &&  emp
)

noncomputable def maxSlidingWindow_entail_wit_8_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) > (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (i) (q_l)))))

noncomputable def maxSlidingWindow_entail_wit_8_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) > (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (i) (q_l)))))

noncomputable def maxSlidingWindow_entail_wit_8_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) > (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (SWMQueueState l ((@replace_Znth Int) (tail) (i) (q_l)) head (tail + 1) (i + 1) k)

noncomputable def maxSlidingWindow_entail_wit_8_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) > (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (tail) (i) (q_l)))) = n)

noncomputable def maxSlidingWindow_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (i >= (k - 1))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head < tail)) (PreH11 : (tail <= (i + 1))) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  EX out_l_2 : (List Int), EX q_l_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head < tail) ” &&
  “ (tail <= (i + 1)) ” &&
  “ (head < n) ” &&
  “ ((0 : Int) <= (Znth head q_l_2 (0 : Int))) ” &&
  “ ((Znth head q_l_2 (0 : Int)) < n) ” &&
  “ (out_idx = ((i - k) + 1)) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx < ((n - k) + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l_2)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l_2) ” &&
  “ (SWMQueueState l q_l_2 head tail (i + 1) k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l_2))) ” &&
  “ (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l_2 (0 : Int)) l (0 : Int))) ”
  &&  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l_2)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l_2)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
) ∨
(
forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (i >= (k - 1))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head < tail)) (PreH11 : (tail <= (i + 1))) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  TT && emp 
|--
  “ (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l (0 : Int)) l (0 : Int))) ” &&
  “ ((Znth head q_l (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth head q_l (0 : Int))) ”
  &&  emp
)

noncomputable def maxSlidingWindow_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (i >= (k - 1))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head < tail)) (PreH11 : (tail <= (i + 1))) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l (0 : Int)) l (0 : Int)))

noncomputable def maxSlidingWindow_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (i >= (k - 1))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head < tail)) (PreH11 : (tail <= (i + 1))) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  ((Znth head q_l (0 : Int)) < n)

noncomputable def maxSlidingWindow_entail_wit_9_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (i >= (k - 1))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head < tail)) (PreH11 : (tail <= (i + 1))) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  ((0 : Int) <= (Znth head q_l (0 : Int)))

noncomputable def maxSlidingWindow_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (((@Zlength Int) (q_l)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1))) (PreH11 : (head < n)) (PreH12 : ((0 : Int) <= (Znth head q_l (0 : Int)))) (PreH13 : ((Znth head q_l (0 : Int)) < n)) (PreH14 : (out_idx = ((i - k) + 1))) (PreH15 : ((0 : Int) <= out_idx)) (PreH16 : (out_idx < ((n - k) + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l (0 : Int)) l (0 : Int)))) ,
  (intArray.seg out (0 : Int) (out_idx + 1) (out_l ++ ((Znth (Znth head q_l (0 : Int)) l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg out (out_idx + 1) ((n - k) + 1))
  ** (intArray.full nums n l)
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  EX out_l_2 : (List Int), EX q_l_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= (i + 1)) ” &&
  “ ((0 : Int) <= (out_idx + 1)) ” &&
  “ ((out_idx + 1) <= ((n - k) + 1)) ” &&
  “ (((i + 1) < k) -> ((out_idx + 1) = (0 : Int))) ” &&
  “ ((k <= (i + 1)) -> ((out_idx + 1) = (((i + 1) - k) + 1))) ” &&
  “ ((k <= (i + 1)) -> (head < tail)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l_2)) = (out_idx + 1)) ” &&
  “ (SWMOutputPrefix l k (out_idx + 1) out_l_2) ” &&
  “ (SWMQueueState l q_l_2 head tail (i + 1) k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l_2))) ”
  &&  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) (out_idx + 1) out_l_2)
  ** (intArray.undef_seg out (out_idx + 1) ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l_2)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
) ∨
(
forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (((@Zlength Int) (q_l)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1))) (PreH11 : (head < n)) (PreH12 : ((0 : Int) <= (Znth head q_l (0 : Int)))) (PreH13 : ((Znth head q_l (0 : Int)) < n)) (PreH14 : (out_idx = ((i - k) + 1))) (PreH15 : ((0 : Int) <= out_idx)) (PreH16 : (out_idx < ((n - k) + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l (0 : Int)) l (0 : Int)))) ,
  TT && emp 
|--
  “ (SWMOutputPrefix l k (((i - k) + 1) + 1) (out_l ++ ((Znth (Znth head q_l (0 : Int)) l (0 : Int)) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((out_l ++ ((Znth (Znth head q_l (0 : Int)) l (0 : Int)) :: (@List.nil Int))))) = (((i - k) + 1) + 1)) ”
  &&  emp
)

noncomputable def maxSlidingWindow_entail_wit_10_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (((@Zlength Int) (q_l)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1))) (PreH11 : (head < n)) (PreH12 : ((0 : Int) <= (Znth head q_l (0 : Int)))) (PreH13 : ((Znth head q_l (0 : Int)) < n)) (PreH14 : (out_idx = ((i - k) + 1))) (PreH15 : ((0 : Int) <= out_idx)) (PreH16 : (out_idx < ((n - k) + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l (0 : Int)) l (0 : Int)))) ,
  (SWMOutputPrefix l k (((i - k) + 1) + 1) (out_l ++ ((Znth (Znth head q_l (0 : Int)) l (0 : Int)) :: (@List.nil Int))))

noncomputable def maxSlidingWindow_entail_wit_10_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (((@Zlength Int) (q_l)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1))) (PreH11 : (head < n)) (PreH12 : ((0 : Int) <= (Znth head q_l (0 : Int)))) (PreH13 : ((Znth head q_l (0 : Int)) < n)) (PreH14 : (out_idx = ((i - k) + 1))) (PreH15 : ((0 : Int) <= out_idx)) (PreH16 : (out_idx < ((n - k) + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l (0 : Int)) l (0 : Int)))) ,
  (((@Zlength Int) ((out_l ++ ((Znth (Znth head q_l (0 : Int)) l (0 : Int)) :: (@List.nil Int))))) = (((i - k) + 1) + 1))

noncomputable def maxSlidingWindow_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (i < (k - 1))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head < tail)) (PreH11 : (tail <= (i + 1))) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  EX out_l_2 : (List Int), EX q_l_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= (i + 1)) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ (((i + 1) < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= (i + 1)) -> (out_idx = (((i + 1) - k) + 1))) ” &&
  “ ((k <= (i + 1)) -> (head < tail)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l_2)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l_2) ” &&
  “ (SWMQueueState l q_l_2 head tail (i + 1) k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l_2))) ”
  &&  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l_2)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l_2)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)

noncomputable def maxSlidingWindow_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (((@Zlength Int) (q_l)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= head)) (PreH9 : (head <= tail)) (PreH10 : (tail <= (i + 1))) (PreH11 : ((0 : Int) <= out_idx)) (PreH12 : (out_idx <= ((n - k) + 1))) (PreH13 : (((i + 1) < k) -> (out_idx = (0 : Int)))) (PreH14 : ((k <= (i + 1)) -> (out_idx = (((i + 1) - k) + 1)))) (PreH15 : ((k <= (i + 1)) -> (head < tail))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  EX out_l_2 : (List Int), EX q_l_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= (i + 1)) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ (((i + 1) < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= (i + 1)) -> (out_idx = (((i + 1) - k) + 1))) ” &&
  “ ((k <= (i + 1)) -> (head < tail)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l_2)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l_2) ” &&
  “ (SWMQueueState l q_l_2 head tail (i + 1) k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l_2))) ”
  &&  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l_2)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l_2)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)

noncomputable def maxSlidingWindow_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((k <= i) -> (head < tail))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  EX out_l_2 : (List Int),
  “ ((0 : Int) <= head) ” &&
  “ ((0 : Int) <= tail) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (SlidingWindowMaximum l k out_l_2) ”
  &&  (intArray.full nums n l)
  ** (intArray.full out ((n - k) + 1) out_l_2)
  ** (intArray.undef_full ( &( "q" ) ) 100000)
) ∨
(
forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((k <= i) -> (head < tail))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (SlidingWindowMaximum l k out_l) ”
  &&  (intArray.undef_full ( &( "q" ) ) 100000)
)

noncomputable def maxSlidingWindow_entail_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((k <= i) -> (head < tail))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (SlidingWindowMaximum l k out_l) ”

noncomputable def maxSlidingWindow_entail_wit_12_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (k : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((k <= i) -> (head < tail))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  (intArray.undef_full ( &( "q" ) ) 100000)

noncomputable def maxSlidingWindow_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((0 : Int) <= head)) (PreH2 : ((0 : Int) <= tail)) (PreH3 : ((0 : Int) <= out_idx)) (PreH4 : (SlidingWindowMaximum l k out_l)) ,
  (intArray.full nums n l)
  ** (intArray.full out ((n - k) + 1) out_l)
|--
  EX out_l_2 : (List Int),
  “ (SlidingWindowMaximum l k out_l_2) ”
  &&  (intArray.full nums n l)
  ** (intArray.full out ((n - k) + 1) out_l_2)

noncomputable def maxSlidingWindow_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (q_init : (List Int)) (z : Int) ,
forall (PreH1 : (z < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (q_init)) = z)) ,
  (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
  ** (intArray.seg ( &( "q" ) ) (0 : Int) z q_init)
  ** (intArray.undef_seg ( &( "q" ) ) z n)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (z < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= n) ” &&
  “ (((@Zlength Int) (q_init)) = z) ”
  &&  (((( &( "q" ) ) + (z * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "q" ) ) (z + 1) n)
  ** (intArray.full nums n l)
  ** (intArray.undef_full out ((n - k) + 1))
  ** (intArray.seg ( &( "q" ) ) (0 : Int) z q_init)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)

noncomputable def maxSlidingWindow_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head < tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueueDropLoopState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) ,
  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (head < tail) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= i) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ ((i < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= i) -> (out_idx = ((i - k) + 1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l) ” &&
  “ (SWMQueueDropLoopState l q_l head tail i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l))) ”
  &&  (((( &( "q" ) ) + (head * sizeof(INT)))) # Int |-> ((Znth head q_l (0 : Int))))
  ** (intArray.missing_i ( &( "q" ) ) head (0 : Int) n q_l)
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)

noncomputable def maxSlidingWindow_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head < tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueuePendingState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (head < tail) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= i) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ ((i < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= i) -> (out_idx = ((i - k) + 1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l) ” &&
  “ (SWMQueuePendingState l q_l head tail i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n))) ”
  &&  (((( &( "q" ) ) + ((tail - 1) * sizeof(INT)))) # Int |-> ((Znth (tail - 1) q_l (0 : Int))))
  ** (intArray.missing_i ( &( "q" ) ) (tail - 1) (0 : Int) n q_l)
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)

noncomputable def maxSlidingWindow_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head < tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueuePendingState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (head < tail) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= i) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ ((i < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= i) -> (out_idx = ((i - k) + 1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l) ” &&
  “ (SWMQueuePendingState l q_l head tail i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n))) ”
  &&  (((nums + ((Znth (tail - 1) q_l (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int))))
  ** (intArray.missing_i nums (Znth (tail - 1) q_l (0 : Int)) (0 : Int) n l)
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)

noncomputable def maxSlidingWindow_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head < tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueuePendingState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (intArray.full nums n l)
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (head < tail) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= i) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ ((i < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= i) -> (out_idx = ((i - k) + 1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l) ” &&
  “ (SWMQueuePendingState l q_l head tail i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n))) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) n l)
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)

noncomputable def maxSlidingWindow_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (((@Zlength Int) (q_l)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : ((0 : Int) <= out_idx)) (PreH13 : (out_idx <= ((n - k) + 1))) (PreH14 : ((i < k) -> (out_idx = (0 : Int)))) (PreH15 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH18 : (((@Zlength Int) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l)) (PreH20 : (SWMQueuePendingState l q_l head tail i k)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (head >= tail) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= i) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ ((i < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= i) -> (out_idx = ((i - k) + 1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l) ” &&
  “ (SWMQueuePendingState l q_l head tail i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n))) ”
  &&  (((( &( "q" ) ) + (tail * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "q" ) ) tail (0 : Int) n q_l)
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)

noncomputable def maxSlidingWindow_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) > (Znth i l (0 : Int)))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (((@Zlength Int) (q_l)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : ((0 : Int) <= out_idx)) (PreH14 : (out_idx <= ((n - k) + 1))) (PreH15 : ((i < k) -> (out_idx = (0 : Int)))) (PreH16 : ((k <= i) -> (out_idx = ((i - k) + 1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueuePendingState l q_l head tail i k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n)))) ,
  (intArray.full nums n l)
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ ((Znth (Znth (tail - 1) q_l (0 : Int)) l (0 : Int)) > (Znth i l (0 : Int))) ” &&
  “ (head < tail) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= i) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx <= ((n - k) + 1)) ” &&
  “ ((i < k) -> (out_idx = (0 : Int))) ” &&
  “ ((k <= i) -> (out_idx = ((i - k) + 1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l) ” &&
  “ (SWMQueuePendingState l q_l head tail i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ ((head < tail) -> (((((0 : Int) <= (tail - 1)) ∧ ((tail - 1) < n)) ∧ ((0 : Int) <= (Znth (tail - 1) q_l (0 : Int)))) ∧ ((Znth (tail - 1) q_l (0 : Int)) < n))) ”
  &&  (((( &( "q" ) ) + (tail * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "q" ) ) tail (0 : Int) n q_l)
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)

noncomputable def maxSlidingWindow_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (((@Zlength Int) (q_l)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1))) (PreH11 : (head < n)) (PreH12 : ((0 : Int) <= (Znth head q_l (0 : Int)))) (PreH13 : ((Znth head q_l (0 : Int)) < n)) (PreH14 : (out_idx = ((i - k) + 1))) (PreH15 : ((0 : Int) <= out_idx)) (PreH16 : (out_idx < ((n - k) + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l (0 : Int)) l (0 : Int)))) ,
  (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head < tail) ” &&
  “ (tail <= (i + 1)) ” &&
  “ (head < n) ” &&
  “ ((0 : Int) <= (Znth head q_l (0 : Int))) ” &&
  “ ((Znth head q_l (0 : Int)) < n) ” &&
  “ (out_idx = ((i - k) + 1)) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx < ((n - k) + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l) ” &&
  “ (SWMQueueState l q_l head tail (i + 1) k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l (0 : Int)) l (0 : Int))) ”
  &&  (((( &( "q" ) ) + (head * sizeof(INT)))) # Int |-> ((Znth head q_l (0 : Int))))
  ** (intArray.missing_i ( &( "q" ) ) head (0 : Int) n q_l)
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)

noncomputable def maxSlidingWindow_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (((@Zlength Int) (q_l)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1))) (PreH11 : (head < n)) (PreH12 : ((0 : Int) <= (Znth head q_l (0 : Int)))) (PreH13 : ((Znth head q_l (0 : Int)) < n)) (PreH14 : (out_idx = ((i - k) + 1))) (PreH15 : ((0 : Int) <= out_idx)) (PreH16 : (out_idx < ((n - k) + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l (0 : Int)) l (0 : Int)))) ,
  (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.full nums n l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head < tail) ” &&
  “ (tail <= (i + 1)) ” &&
  “ (head < n) ” &&
  “ ((0 : Int) <= (Znth head q_l (0 : Int))) ” &&
  “ ((Znth head q_l (0 : Int)) < n) ” &&
  “ (out_idx = ((i - k) + 1)) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx < ((n - k) + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l) ” &&
  “ (SWMQueueState l q_l head tail (i + 1) k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l (0 : Int)) l (0 : Int))) ”
  &&  (((nums + ((Znth head q_l (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth head q_l (0 : Int)) l (0 : Int))))
  ** (intArray.missing_i nums (Znth head q_l (0 : Int)) (0 : Int) n l)
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)

noncomputable def maxSlidingWindow_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (k : Int) (out : Int) (out_l : (List Int)) (q_l : (List Int)) (i : Int) (head : Int) (tail : Int) (out_idx : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (((@Zlength Int) (q_l)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1))) (PreH11 : (head < n)) (PreH12 : ((0 : Int) <= (Znth head q_l (0 : Int)))) (PreH13 : ((Znth head q_l (0 : Int)) < n)) (PreH14 : (out_idx = ((i - k) + 1))) (PreH15 : ((0 : Int) <= out_idx)) (PreH16 : (out_idx < ((n - k) + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH19 : (((@Zlength Int) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l)) (PreH21 : (SWMQueueState l q_l head tail (i + 1) k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l)))) (PreH24 : (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l (0 : Int)) l (0 : Int)))) ,
  (intArray.full nums n l)
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg out out_idx ((n - k) + 1))
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)
|--
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (((@Zlength Int) (q_l)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head < tail) ” &&
  “ (tail <= (i + 1)) ” &&
  “ (head < n) ” &&
  “ ((0 : Int) <= (Znth head q_l (0 : Int))) ” &&
  “ ((Znth head q_l (0 : Int)) < n) ” &&
  “ (out_idx = ((i - k) + 1)) ” &&
  “ ((0 : Int) <= out_idx) ” &&
  “ (out_idx < ((n - k) + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ (((@Zlength Int) (out_l)) = out_idx) ” &&
  “ (SWMOutputPrefix l k out_idx out_l) ” &&
  “ (SWMQueueState l q_l head tail (i + 1) k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (n)) ((@sublist Int) (head) (tail) (q_l))) ” &&
  “ (WindowMaxValue l ((i - k) + 1) (i + 1) (Znth (Znth head q_l (0 : Int)) l (0 : Int))) ”
  &&  (((out + (out_idx * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out (out_idx + 1) ((n - k) + 1))
  ** (intArray.full nums n l)
  ** (intArray.full ( &( "q" ) ) n q_l)
  ** (intArray.seg out (0 : Int) out_idx out_l)
  ** (intArray.undef_seg ( &( "q" ) ) n 100000)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_maxSlidingWindow_safety_wit_1 : maxSlidingWindow_safety_wit_1 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_2 : maxSlidingWindow_safety_wit_2 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_3 : maxSlidingWindow_safety_wit_3 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_4 : maxSlidingWindow_safety_wit_4 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_5 : maxSlidingWindow_safety_wit_5 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_6 : maxSlidingWindow_safety_wit_6 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_7 : maxSlidingWindow_safety_wit_7 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_8 : maxSlidingWindow_safety_wit_8 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_9 : maxSlidingWindow_safety_wit_9 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_10 : maxSlidingWindow_safety_wit_10 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_11 : maxSlidingWindow_safety_wit_11 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_12 : maxSlidingWindow_safety_wit_12 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_13 : maxSlidingWindow_safety_wit_13 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_14 : maxSlidingWindow_safety_wit_14 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_15 : maxSlidingWindow_safety_wit_15 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_16 : maxSlidingWindow_safety_wit_16 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_17 : maxSlidingWindow_safety_wit_17 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_18 : maxSlidingWindow_safety_wit_18 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_19 : maxSlidingWindow_safety_wit_19 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_20 : maxSlidingWindow_safety_wit_20 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_21 : maxSlidingWindow_safety_wit_21 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_22 : maxSlidingWindow_safety_wit_22 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_23 : maxSlidingWindow_safety_wit_23 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_24 : maxSlidingWindow_safety_wit_24 (programVariables := programVariables)
  proof_of_maxSlidingWindow_safety_wit_25 : maxSlidingWindow_safety_wit_25 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_10_2 : maxSlidingWindow_entail_wit_10_2 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_11 : maxSlidingWindow_entail_wit_11 (programVariables := programVariables)
  proof_of_maxSlidingWindow_return_wit_1 : maxSlidingWindow_return_wit_1 (programVariables := programVariables)
  proof_of_maxSlidingWindow_partial_solve_wit_1 : maxSlidingWindow_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_maxSlidingWindow_partial_solve_wit_2 : maxSlidingWindow_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_maxSlidingWindow_partial_solve_wit_3 : maxSlidingWindow_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_maxSlidingWindow_partial_solve_wit_4 : maxSlidingWindow_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_maxSlidingWindow_partial_solve_wit_5 : maxSlidingWindow_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_maxSlidingWindow_partial_solve_wit_6 : maxSlidingWindow_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_maxSlidingWindow_partial_solve_wit_7 : maxSlidingWindow_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_maxSlidingWindow_partial_solve_wit_8 : maxSlidingWindow_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_maxSlidingWindow_partial_solve_wit_9 : maxSlidingWindow_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_maxSlidingWindow_partial_solve_wit_10 : maxSlidingWindow_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_1 : maxSlidingWindow_entail_wit_1 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_2 : maxSlidingWindow_entail_wit_2 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_3 : maxSlidingWindow_entail_wit_3 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_4 : maxSlidingWindow_entail_wit_4 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_5 : maxSlidingWindow_entail_wit_5 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_6_1 : maxSlidingWindow_entail_wit_6_1 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_6_2 : maxSlidingWindow_entail_wit_6_2 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_7 : maxSlidingWindow_entail_wit_7 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_8_1 : maxSlidingWindow_entail_wit_8_1 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_8_2 : maxSlidingWindow_entail_wit_8_2 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_9 : maxSlidingWindow_entail_wit_9 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_10_1 : maxSlidingWindow_entail_wit_10_1 (programVariables := programVariables)
  proof_of_maxSlidingWindow_entail_wit_12 : maxSlidingWindow_entail_wit_12 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_goal
