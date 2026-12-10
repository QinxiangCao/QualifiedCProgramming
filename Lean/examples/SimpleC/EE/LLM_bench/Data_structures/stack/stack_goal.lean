import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Data_structures.stack.stack_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Data_structures.stack.stack_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

local instance : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

private noncomputable abbrev charArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray
private noncomputable abbrev charArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray2
private noncomputable abbrev charArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray3
private noncomputable abbrev charPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharPtrArray2
private noncomputable abbrev ucharArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray
private noncomputable abbrev ucharArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray2
private noncomputable abbrev ucharArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray3
private noncomputable abbrev ucharPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharPtrArray2
private noncomputable abbrev shortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray
private noncomputable abbrev shortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray2
private noncomputable abbrev shortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray3
private noncomputable abbrev shortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortPtrArray2
private noncomputable abbrev ushortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray
private noncomputable abbrev ushortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray2
private noncomputable abbrev ushortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray3
private noncomputable abbrev ushortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortPtrArray2
private noncomputable abbrev intArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray
private noncomputable abbrev intArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray2
private noncomputable abbrev intArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray3
private noncomputable abbrev intPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntPtrArray2
private noncomputable abbrev uintArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray
private noncomputable abbrev uintArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray2
private noncomputable abbrev uintArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray3
private noncomputable abbrev uintPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntPtrArray2
private noncomputable abbrev int64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array
private noncomputable abbrev int64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array2
private noncomputable abbrev int64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array3
private noncomputable abbrev int64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64PtrArray2
private noncomputable abbrev uint64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array
private noncomputable abbrev uint64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array2
private noncomputable abbrev uint64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array3
private noncomputable abbrev uint64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64PtrArray2
private noncomputable abbrev boolArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray
private noncomputable abbrev boolArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray2
private noncomputable abbrev boolArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray3
private noncomputable abbrev int128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array
private noncomputable abbrev int128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array2
private noncomputable abbrev int128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array3
private noncomputable abbrev uint128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array
private noncomputable abbrev uint128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array2
private noncomputable abbrev uint128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array3
private noncomputable abbrev floatArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray
private noncomputable abbrev floatArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray2
private noncomputable abbrev floatArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray3
private noncomputable abbrev doubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray
private noncomputable abbrev doubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray2
private noncomputable abbrev doubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray3
private noncomputable abbrev longDoubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray
private noncomputable abbrev longDoubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray3
private noncomputable abbrev ptrArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray
private noncomputable abbrev ptrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray2
private noncomputable abbrev ptrArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray3
private noncomputable abbrev ptrPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrPtrArray2
private noncomputable abbrev store_string := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_string

private noncomputable abbrev store_stringLit := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_stringLit

noncomputable def push_return_wit_1 : Prop :=
  (
forall (before : sll) (stack : Int) (n : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < stack_capacity)) ,
  (((stack + (n * sizeof(INT)))) # Int |-> (x))
  ** (store_stack stack before n)
|--
  (store_stack stack (sll_cons (x) (before)) (n + 1))
) ∨
(
forall (before : sll) (stack : Int) (n : Int) (x : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < stack_capacity)) ,
  (((stack + (n * sizeof(INT)))) # Int |-> (x))
  ** (store_stack stack before n)
|--
  (store_stack stack (sll_cons (x) (before)) (n + 1))
)

noncomputable def push_return_wit_1_split_goal_spatial : Prop :=
  forall (before : sll) (stack : Int) (n : Int) (x : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < stack_capacity)) ,
  (((stack + (n * sizeof(INT)))) # Int |-> (x))
  ** (store_stack stack before n)
|--
  (store_stack stack (sll_cons (x) (before)) (n + 1))

noncomputable def push_partial_solve_wit_1 : Prop :=
  forall (before : sll) (stack : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < stack_capacity)) ,
  (store_stack stack before n)
  ** (intArray.undef_seg stack n (n + 1))
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < stack_capacity) ”
  &&  (((stack + (n * sizeof(INT)))) # Int |->_)
  ** (store_stack stack before n)

noncomputable def pop_safety_wit_1 : Prop :=
  forall (top : Int) (rest : sll) (stack : Int) (n : Int) (concrete : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n)) ,
  ((( &( "ret" ) )) # Int |->_)
  ** ((( &( "stack" ) )) # Ptr |-> (stack))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full stack n concrete)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def pop_safety_wit_2 : Prop :=
  forall (top : Int) (rest : sll) (stack : Int) (n : Int) (concrete : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n)) ,
  ((( &( "ret" ) )) # Int |->_)
  ** ((( &( "stack" ) )) # Ptr |-> (stack))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full stack n concrete)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_entail_wit_1 : Prop :=
  (
forall (top : Int) (rest : sll) (stack : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) ,
  (store_stack stack (sll_cons (top) (rest)) n)
|--
  EX concrete : (List Int),
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (stack_representation (sll_cons (top) (rest)) concrete n) ”
  &&  (intArray.full stack n concrete)
) ∨
(
forall (top : Int) (rest : sll) (stack : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) ,
  (store_stack stack (sll_cons (top) (rest)) n)
|--
  EX concrete : (List Int),
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (stack_representation (sll_cons (top) (rest)) concrete n) ”
  &&  (intArray.full stack n concrete)
)

noncomputable def pop_return_wit_1 : Prop :=
  (
forall (top : Int) (rest : sll) (stack : Int) (n : Int) (concrete : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n)) ,
  (intArray.full stack n concrete)
|--
  “ ((Znth (n - 1) concrete (0 : Int)) = top) ”
  &&  (store_stack stack rest (n - 1))
  ** (intArray.undef_seg stack (n - 1) n)
) ∨
(
forall (top : Int) (rest : sll) (stack : Int) (n : Int) (concrete : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n)) ,
  (intArray.full stack n concrete)
|--
  “ ((Znth (n - 1) concrete (0 : Int)) = top) ”
  &&  (store_stack stack rest (n - 1))
  ** (intArray.undef_seg stack (n - 1) n)
)

noncomputable def pop_return_wit_1_split_goal_1 : Prop :=
  forall (top : Int) (rest : sll) (stack : Int) (n : Int) (concrete : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n)) ,
  (intArray.full stack n concrete)
|--
  “ ((Znth (n - 1) concrete (0 : Int)) = top) ”

noncomputable def pop_return_wit_1_split_goal_spatial : Prop :=
  forall (top : Int) (rest : sll) (stack : Int) (n : Int) (concrete : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n)) ,
  (intArray.full stack n concrete)
|--
  (store_stack stack rest (n - 1))
  ** (intArray.undef_seg stack (n - 1) n)

noncomputable def pop_partial_solve_wit_1 : Prop :=
  forall (top : Int) (rest : sll) (stack : Int) (n : Int) (concrete : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n)) ,
  (intArray.full stack n concrete)
|--
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (stack_representation (sll_cons (top) (rest)) concrete n) ”
  &&  (((stack + ((n - 1) * sizeof(INT)))) # Int |-> ((Znth (n - 1) concrete (0 : Int))))
  ** (intArray.missing_i stack (n - 1) (0 : Int) n concrete)

noncomputable def build_safety_wit_1 : Prop :=
  forall (input : (List Int)) (stack : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= stack_capacity)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "stack" ) )) # Ptr |-> (stack))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full stack n input)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_2 : Prop :=
  forall (input : (List Int)) (stack : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) ,
  ((( &( "stack" ) )) # Ptr |-> (stack))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full stack n input)
|--
  “ False ”

noncomputable def build_safety_wit_3 : Prop :=
  forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) (x : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input (0 : Int)))) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (store_stack stack (sll_cons (x) («prefix»)) (i + 1))
  ** ((( &( "stack" ) )) # Ptr |-> (stack))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg stack (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def build_safety_wit_4 : Prop :=
  forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) (x : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input (0 : Int)))) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (store_stack stack (sll_cons (x) («prefix»)) (i + 1))
  ** ((( &( "stack" ) )) # Ptr |-> (stack))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg stack (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_entail_wit_1 : Prop :=
  forall (input : (List Int)) (stack : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= stack_capacity)) ,
  (intArray.full stack n input)
|--
  (“ (n = (0 : Int)) ” &&
  “ (1 = 1) ”
  &&  (intArray.full stack n input))
  ||
  (EX «prefix» : sll,
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildStackPrefix «prefix» input 1) ”
  &&  (store_stack stack «prefix» 1)
  ** (intArray.seg stack 1 n ((@sublist Int) (1) (n) (input))))

noncomputable def build_entail_wit_2 : Prop :=
  (
forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (intArray.seg stack i n ((@sublist Int) (i) (n) (input)))
  ** (store_stack stack «prefix» i)
|--
  EX prefix_2 : sll,
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth (i - i) ((@sublist Int) (i) (n) (input)) (0 : Int)) = (Znth i input (0 : Int))) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildStackPrefix prefix_2 input i) ”
  &&  (store_stack stack prefix_2 i)
  ** (intArray.undef_seg stack i (i + 1))
  ** (intArray.seg stack (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
) ∨
(
forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (intArray.seg stack i n ((@sublist Int) (i) (n) (input)))
  ** (store_stack stack «prefix» i)
|--
  EX prefix_2 : sll,
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth (i - i) ((@sublist Int) (i) (n) (input)) (0 : Int)) = (Znth i input (0 : Int))) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildStackPrefix prefix_2 input i) ”
  &&  (store_stack stack prefix_2 i)
  ** (intArray.undef_seg stack i (i + 1))
  ** (intArray.seg stack (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
)

noncomputable def build_entail_wit_3 : Prop :=
  (
forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) (x : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input (0 : Int)))) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (store_stack stack (sll_cons (x) («prefix»)) (i + 1))
  ** (intArray.seg stack (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
|--
  EX prefix_2 : sll,
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildStackPrefix prefix_2 input (i + 1)) ”
  &&  (store_stack stack prefix_2 (i + 1))
  ** (intArray.seg stack (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
) ∨
(
forall (input : (List Int)) (n : Int) («prefix» : sll) (i : Int) (x : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input (0 : Int)))) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  TT && emp 
|--
  EX prefix_2 : sll,
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (input))) ” &&
  “ (BuildStackPrefix (sll_cons ((Znth i input (0 : Int))) («prefix»)) input (i + 1)) ”
  &&  emp
)

noncomputable def build_return_wit_1 : Prop :=
  (
forall (input : (List Int)) (stack : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) ,
  (intArray.full stack n input)
|--
  (store_stack stack (sll_from_array (input)) n)
) ∨
(
forall (input : (List Int)) (stack : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) ,
  (intArray.full stack n input)
|--
  (store_stack stack (sll_from_array (input)) n)
)

noncomputable def build_return_wit_1_split_goal_spatial : Prop :=
  forall (input : (List Int)) (stack : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) ,
  (intArray.full stack n input)
|--
  (store_stack stack (sll_from_array (input)) n)

noncomputable def build_return_wit_2 : Prop :=
  (
forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (store_stack stack «prefix» i)
  ** (intArray.seg stack i n ((@sublist Int) (i) (n) (input)))
|--
  (store_stack stack (sll_from_array (input)) n)
) ∨
(
forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (store_stack stack «prefix» i)
  ** (intArray.seg stack i n ((@sublist Int) (i) (n) (input)))
|--
  (store_stack stack (sll_from_array (input)) n)
)

noncomputable def build_return_wit_2_split_goal_spatial : Prop :=
  forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (store_stack stack «prefix» i)
  ** (intArray.seg stack i n ((@sublist Int) (i) (n) (input)))
|--
  (store_stack stack (sll_from_array (input)) n)

noncomputable def build_partial_solve_wit_1 : Prop :=
  forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (store_stack stack «prefix» i)
  ** (intArray.seg stack i n ((@sublist Int) (i) (n) (input)))
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildStackPrefix «prefix» input i) ”
  &&  (((stack + (i * sizeof(INT)))) # Int |-> ((Znth (i - i) ((@sublist Int) (i) (n) (input)) (0 : Int))))
  ** (intArray.missing_i stack i i n ((@sublist Int) (i) (n) (input)))
  ** (store_stack stack «prefix» i)

noncomputable def build_partial_solve_wit_2 : Prop :=
  forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) (x : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input (0 : Int)))) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (store_stack stack «prefix» i)
  ** (intArray.undef_seg stack i (i + 1))
  ** (intArray.seg stack (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < stack_capacity) ” &&
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (x = (Znth i input (0 : Int))) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildStackPrefix «prefix» input i) ”
  &&  (store_stack stack «prefix» i)
  ** (intArray.undef_seg stack i (i + 1))
  ** (intArray.seg stack (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))


structure VC_Correct : Type where
  proof_of_push_partial_solve_wit_1 : push_partial_solve_wit_1
  proof_of_pop_safety_wit_1 : pop_safety_wit_1
  proof_of_pop_safety_wit_2 : pop_safety_wit_2
  proof_of_pop_partial_solve_wit_1 : pop_partial_solve_wit_1
  proof_of_build_safety_wit_1 : build_safety_wit_1
  proof_of_build_safety_wit_2 : build_safety_wit_2
  proof_of_build_safety_wit_3 : build_safety_wit_3
  proof_of_build_safety_wit_4 : build_safety_wit_4
  proof_of_build_partial_solve_wit_1 : build_partial_solve_wit_1
  proof_of_build_partial_solve_wit_2 : build_partial_solve_wit_2
  proof_of_push_return_wit_1 : push_return_wit_1
  proof_of_pop_entail_wit_1 : pop_entail_wit_1
  proof_of_pop_return_wit_1 : pop_return_wit_1
  proof_of_build_entail_wit_1 : build_entail_wit_1
  proof_of_build_entail_wit_2 : build_entail_wit_2
  proof_of_build_entail_wit_3 : build_entail_wit_3
  proof_of_build_return_wit_1 : build_return_wit_1
  proof_of_build_return_wit_2 : build_return_wit_2

end SimpleC.EE.LLM_bench.Data_structures.stack.stack_goal
