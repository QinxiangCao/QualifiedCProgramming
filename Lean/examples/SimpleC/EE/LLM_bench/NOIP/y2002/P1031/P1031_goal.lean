import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program
import SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program_spec
import SimpleC.EE.LLM_bench.NOIP.y2002.P1031.p1031_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program
open SimpleC.EE.LLM_bench.NOIP.y2002.P1031.p1031_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P1031_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def min_moves_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH5 : (Z.divide n (sum (cards)))) ,
  ((( &( "total" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n cards)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def min_moves_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH5 : (Z.divide n (sum (cards)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "total" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n cards)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def min_moves_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
|--
  “ ((total + (Znth i cards (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (total + (Znth i cards (0 : Int)))) ”
) ∨
(
forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
|--
  “ ((total + (Znth i cards (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (total + (Znth i cards (0 : Int)))) ”
)

noncomputable def min_moves_safety_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
|--
  “ ((total + (Znth i cards (0 : Int))) <= INT_MAX) ”

noncomputable def min_moves_safety_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
|--
  “ ((INT_MIN) <= (total + (Znth i cards (0 : Int)))) ”

noncomputable def min_moves_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> ((total + (Znth i cards (0 : Int)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def min_moves_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> ((total + (Znth i cards (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def min_moves_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  ((( &( "avg" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full a n cards)
|--
  “ ((total ≠ (INT_MIN)) ∨ (n ≠ (-1))) ” &&
  “ (n ≠ (0 : Int)) ”

noncomputable def min_moves_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  ((( &( "balance" ) )) # Int |->_)
  ** ((( &( "avg" ) )) # Int |-> ((Z.quot total n)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full a n cards)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def min_moves_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  ((( &( "moves" ) )) # Int |->_)
  ** ((( &( "balance" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "avg" ) )) # Int |-> ((Z.quot total n)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full a n cards)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def min_moves_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  ((( &( "moves" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "balance" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "avg" ) )) # Int |-> ((Z.quot total n)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full a n cards)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def min_moves_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= (n - 1))) (PreH5 : ((0 : Int) <= moves)) (PreH6 : (moves <= i)) (PreH7 : (total = (sum (cards)))) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= 1000000)) (PreH10 : (1 <= avg)) (PreH11 : (avg <= 10000)) (PreH12 : ((sum (cards)) = (n * avg))) (PreH13 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH14 : (((-10000) * i) <= balance)) (PreH15 : (balance <= (10000 * i))) (PreH16 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (balance))
  ** (intArray.full a n cards)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def min_moves_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= (n - 1))) (PreH5 : ((0 : Int) <= moves)) (PreH6 : (moves <= i)) (PreH7 : (total = (sum (cards)))) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= 1000000)) (PreH10 : (1 <= avg)) (PreH11 : (avg <= 10000)) (PreH12 : ((sum (cards)) = (n * avg))) (PreH13 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH14 : (((-10000) * i) <= balance)) (PreH15 : (balance <= (10000 * i))) (PreH16 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (balance))
  ** (intArray.full a n cards)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def min_moves_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg))) (PreH14 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH15 : (((-10000) * i) <= balance)) (PreH16 : (balance <= (10000 * i))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (balance))
|--
  “ (((balance + (Znth i cards (0 : Int))) - avg) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((balance + (Znth i cards (0 : Int))) - avg)) ”
) ∨
(
forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg))) (PreH14 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH15 : (((-10000) * i) <= balance)) (PreH16 : (balance <= (10000 * i))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (balance))
|--
  “ (((balance + (Znth i cards (0 : Int))) - avg) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((balance + (Znth i cards (0 : Int))) - avg)) ”
)

noncomputable def min_moves_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg))) (PreH14 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH15 : (((-10000) * i) <= balance)) (PreH16 : (balance <= (10000 * i))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (balance))
|--
  “ (((balance + (Znth i cards (0 : Int))) - avg) <= INT_MAX) ”

noncomputable def min_moves_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg))) (PreH14 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH15 : (((-10000) * i) <= balance)) (PreH16 : (balance <= (10000 * i))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (balance))
|--
  “ ((INT_MIN) <= ((balance + (Znth i cards (0 : Int))) - avg)) ”

noncomputable def min_moves_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg))) (PreH14 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH15 : (((-10000) * i) <= balance)) (PreH16 : (balance <= (10000 * i))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (balance))
|--
  “ ((balance + (Znth i cards (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (balance + (Znth i cards (0 : Int)))) ”
) ∨
(
forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg))) (PreH14 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH15 : (((-10000) * i) <= balance)) (PreH16 : (balance <= (10000 * i))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (balance))
|--
  “ ((balance + (Znth i cards (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (balance + (Znth i cards (0 : Int)))) ”
)

noncomputable def min_moves_safety_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg))) (PreH14 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH15 : (((-10000) * i) <= balance)) (PreH16 : (balance <= (10000 * i))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (balance))
|--
  “ ((balance + (Znth i cards (0 : Int))) <= INT_MAX) ”

noncomputable def min_moves_safety_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg))) (PreH14 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH15 : (((-10000) * i) <= balance)) (PreH16 : (balance <= (10000 * i))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (balance))
|--
  “ ((INT_MIN) <= (balance + (Znth i cards (0 : Int)))) ”

noncomputable def min_moves_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg))) (PreH14 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH15 : (((-10000) * i) <= balance)) (PreH16 : (balance <= (10000 * i))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (((balance + (Znth i cards (0 : Int))) - avg)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def min_moves_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) ≠ (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (((balance + (Znth i cards (0 : Int))) - avg)))
|--
  “ ((moves + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (moves + 1)) ”

noncomputable def min_moves_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) ≠ (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (((balance + (Znth i cards (0 : Int))) - avg)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def min_moves_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) ≠ (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> ((moves + 1)))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (((balance + (Znth i cards (0 : Int))) - avg)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def min_moves_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) ≠ (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> ((moves + 1)))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (((balance + (Znth i cards (0 : Int))) - avg)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def min_moves_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) = (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (((balance + (Znth i cards (0 : Int))) - avg)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def min_moves_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) = (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "avg" ) )) # Int |-> (avg))
  ** ((( &( "balance" ) )) # Int |-> (((balance + (Znth i cards (0 : Int))) - avg)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def min_moves_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cards : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH5 : (Z.divide n (sum (cards)))) ,
  (intArray.full a n cards)
|--
  EX quotient : Int,
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (10000 * (0 : Int))) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (cards))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) cards) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards) ” &&
  “ ((sum (cards)) = (n * quotient)) ”
  &&  (intArray.full a n cards)
) ∨
(
forall (cards : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH5 : (Z.divide n (sum (cards)))) ,
  TT && emp 
|--
  EX quotient : Int,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (10000 * (0 : Int))) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (cards))))) ” &&
  “ ((sum (cards)) = (n * quotient)) ”
  &&  emp
)

noncomputable def min_moves_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  (intArray.full a n cards)
|--
  EX quotient_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (total + (Znth i cards (0 : Int)))) ” &&
  “ ((total + (Znth i cards (0 : Int))) <= (10000 * (i + 1))) ” &&
  “ ((total + (Znth i cards (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (cards))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) cards) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards) ” &&
  “ ((sum (cards)) = (n * quotient_2)) ”
  &&  (intArray.full a n cards)
) ∨
(
forall (cards : (List Int)) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  TT && emp 
|--
  “ ((total + (Znth i cards (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (cards))))) ” &&
  “ ((total + (Znth i cards (0 : Int))) <= (10000 * (i + 1))) ” &&
  “ ((0 : Int) <= (total + (Znth i cards (0 : Int)))) ”
  &&  emp
)

noncomputable def min_moves_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  ((total + (Znth i cards (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (cards)))))

noncomputable def min_moves_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  ((total + (Znth i cards (0 : Int))) <= (10000 * (i + 1)))

noncomputable def min_moves_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  ((0 : Int) <= (total + (Znth i cards (0 : Int))))

noncomputable def min_moves_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  (intArray.full a n cards)
|--
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (total = (sum (cards))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 1000000) ” &&
  “ (1 <= (Z.quot total n)) ” &&
  “ ((Z.quot total n) <= 10000) ” &&
  “ ((sum (cards)) = (n * (Z.quot total n))) ” &&
  “ ((0 : Int) = ((sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (cards)))) - ((0 : Int) * (Z.quot total n)))) ” &&
  “ (((-10000) * (0 : Int)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (10000 * (0 : Int))) ” &&
  “ ((0 : Int) = (prefix_imbalance_count (cards) ((Z.quot total n)) ((0 : Int)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) cards) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards) ”
  &&  (intArray.full a n cards)
) ∨
(
forall (cards : (List Int)) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  TT && emp 
|--
  “ ((0 : Int) = (prefix_imbalance_count (cards) ((Z.quot total n)) ((0 : Int)))) ” &&
  “ ((0 : Int) = ((sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (cards)))) - ((0 : Int) * (Z.quot total n)))) ” &&
  “ ((n * quotient) = (n * (Z.quot total n))) ” &&
  “ ((Z.quot total n) <= 10000) ” &&
  “ (1 <= (Z.quot total n)) ” &&
  “ (total = (n * quotient)) ”
  &&  emp
)

noncomputable def min_moves_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  ((0 : Int) = (prefix_imbalance_count (cards) ((Z.quot total n)) ((0 : Int))))

noncomputable def min_moves_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  ((0 : Int) = ((sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (cards)))) - ((0 : Int) * (Z.quot total n))))

noncomputable def min_moves_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  ((n * quotient) = (n * (Z.quot total n)))

noncomputable def min_moves_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  ((Z.quot total n) <= 10000)

noncomputable def min_moves_entail_wit_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  (1 <= (Z.quot total n))

noncomputable def min_moves_entail_wit_3_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  (total = (n * quotient))

noncomputable def min_moves_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) ≠ (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
|--
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((0 : Int) <= (moves + 1)) ” &&
  “ ((moves + 1) <= (i + 1)) ” &&
  “ (total = (sum (cards))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 1000000) ” &&
  “ (1 <= avg) ” &&
  “ (avg <= 10000) ” &&
  “ ((sum (cards)) = (n * avg)) ” &&
  “ (((balance + (Znth i cards (0 : Int))) - avg) = ((sum (((@sublist Int) ((0 : Int)) ((i + 1)) (cards)))) - ((i + 1) * avg))) ” &&
  “ (((-10000) * (i + 1)) <= ((balance + (Znth i cards (0 : Int))) - avg)) ” &&
  “ (((balance + (Znth i cards (0 : Int))) - avg) <= (10000 * (i + 1))) ” &&
  “ ((moves + 1) = (prefix_imbalance_count (cards) (avg) ((i + 1)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) cards) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards) ”
  &&  (intArray.full a n cards)
) ∨
(
forall (cards : (List Int)) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) ≠ (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  TT && emp 
|--
  “ ((moves + 1) = (prefix_imbalance_count (cards) (avg) ((i + 1)))) ” &&
  “ (((balance + (Znth i cards (0 : Int))) - avg) <= (10000 * (i + 1))) ” &&
  “ (((-10000) * (i + 1)) <= ((balance + (Znth i cards (0 : Int))) - avg)) ” &&
  “ (((balance + (Znth i cards (0 : Int))) - avg) = ((sum (((@sublist Int) ((0 : Int)) ((i + 1)) (cards)))) - ((i + 1) * avg))) ”
  &&  emp
)

noncomputable def min_moves_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) ≠ (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  ((moves + 1) = (prefix_imbalance_count (cards) (avg) ((i + 1))))

noncomputable def min_moves_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) ≠ (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (((balance + (Znth i cards (0 : Int))) - avg) <= (10000 * (i + 1)))

noncomputable def min_moves_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) ≠ (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (((-10000) * (i + 1)) <= ((balance + (Znth i cards (0 : Int))) - avg))

noncomputable def min_moves_entail_wit_4_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) ≠ (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (((balance + (Znth i cards (0 : Int))) - avg) = ((sum (((@sublist Int) ((0 : Int)) ((i + 1)) (cards)))) - ((i + 1) * avg)))

noncomputable def min_moves_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) = (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
|--
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((0 : Int) <= moves) ” &&
  “ (moves <= (i + 1)) ” &&
  “ (total = (sum (cards))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 1000000) ” &&
  “ (1 <= avg) ” &&
  “ (avg <= 10000) ” &&
  “ ((sum (cards)) = (n * avg)) ” &&
  “ (((balance + (Znth i cards (0 : Int))) - avg) = ((sum (((@sublist Int) ((0 : Int)) ((i + 1)) (cards)))) - ((i + 1) * avg))) ” &&
  “ (((-10000) * (i + 1)) <= ((balance + (Znth i cards (0 : Int))) - avg)) ” &&
  “ (((balance + (Znth i cards (0 : Int))) - avg) <= (10000 * (i + 1))) ” &&
  “ (moves = (prefix_imbalance_count (cards) (avg) ((i + 1)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) cards) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards) ”
  &&  (intArray.full a n cards)
) ∨
(
forall (cards : (List Int)) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) = (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  TT && emp 
|--
  “ (moves = (prefix_imbalance_count (cards) (avg) ((i + 1)))) ” &&
  “ ((0 : Int) = ((sum (((@sublist Int) ((0 : Int)) ((i + 1)) (cards)))) - ((i + 1) * avg))) ”
  &&  emp
)

noncomputable def min_moves_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) = (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (moves = (prefix_imbalance_count (cards) (avg) ((i + 1))))

noncomputable def min_moves_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (((balance + (Znth i cards (0 : Int))) - avg) = (0 : Int))) (PreH2 : (i < (n - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg))) (PreH15 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH16 : (((-10000) * i) <= balance)) (PreH17 : (balance <= (10000 * i))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  ((0 : Int) = ((sum (((@sublist Int) ((0 : Int)) ((i + 1)) (cards)))) - ((i + 1) * avg)))

noncomputable def min_moves_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg))) (PreH14 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH15 : (((-10000) * i) <= balance)) (PreH16 : (balance <= (10000 * i))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
|--
  “ (MinimumCardMoves cards moves) ”
  &&  (intArray.full a n cards)
) ∨
(
forall (cards : (List Int)) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg))) (PreH14 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH15 : (((-10000) * i) <= balance)) (PreH16 : (balance <= (10000 * i))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  TT && emp 
|--
  “ (MinimumCardMoves cards moves) ”
  &&  emp
)

noncomputable def min_moves_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg))) (PreH14 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH15 : (((-10000) * i) <= balance)) (PreH16 : (balance <= (10000 * i))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (MinimumCardMoves cards moves)

noncomputable def min_moves_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (quotient : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= (10000 * i))) (PreH8 : (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards)))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) (PreH11 : ((sum (cards)) = (n * quotient))) ,
  (intArray.full a n cards)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (10000 * i)) ” &&
  “ (total = (sum (((@sublist Int) ((0 : Int)) (i) (cards))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) cards) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards) ” &&
  “ ((sum (cards)) = (n * quotient)) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i cards (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n cards)

noncomputable def min_moves_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cards : (List Int)) (a : Int) (n : Int) (i : Int) (moves : Int) (total : Int) (avg : Int) (balance : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg))) (PreH14 : (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg)))) (PreH15 : (((-10000) * i) <= balance)) (PreH16 : (balance <= (10000 * i))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) cards)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards)) ,
  (intArray.full a n cards)
|--
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ ((0 : Int) <= moves) ” &&
  “ (moves <= i) ” &&
  “ (total = (sum (cards))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 1000000) ” &&
  “ (1 <= avg) ” &&
  “ (avg <= 10000) ” &&
  “ ((sum (cards)) = (n * avg)) ” &&
  “ (balance = ((sum (((@sublist Int) ((0 : Int)) (i) (cards)))) - (i * avg))) ” &&
  “ (((-10000) * i) <= balance) ” &&
  “ (balance <= (10000 * i)) ” &&
  “ (moves = (prefix_imbalance_count (cards) (avg) (i))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) cards) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) cards) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i cards (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n cards)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_min_moves_safety_wit_1 : min_moves_safety_wit_1 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_2 : min_moves_safety_wit_2 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_4 : min_moves_safety_wit_4 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_5 : min_moves_safety_wit_5 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_6 : min_moves_safety_wit_6 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_7 : min_moves_safety_wit_7 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_8 : min_moves_safety_wit_8 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_9 : min_moves_safety_wit_9 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_10 : min_moves_safety_wit_10 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_11 : min_moves_safety_wit_11 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_14 : min_moves_safety_wit_14 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_15 : min_moves_safety_wit_15 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_16 : min_moves_safety_wit_16 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_17 : min_moves_safety_wit_17 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_18 : min_moves_safety_wit_18 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_19 : min_moves_safety_wit_19 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_20 : min_moves_safety_wit_20 (programVariables := programVariables)
  proof_of_min_moves_partial_solve_wit_1 : min_moves_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_min_moves_partial_solve_wit_2 : min_moves_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_3 : min_moves_safety_wit_3 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_12 : min_moves_safety_wit_12 (programVariables := programVariables)
  proof_of_min_moves_safety_wit_13 : min_moves_safety_wit_13 (programVariables := programVariables)
  proof_of_min_moves_entail_wit_1 : min_moves_entail_wit_1 (programVariables := programVariables)
  proof_of_min_moves_entail_wit_2 : min_moves_entail_wit_2 (programVariables := programVariables)
  proof_of_min_moves_entail_wit_3 : min_moves_entail_wit_3 (programVariables := programVariables)
  proof_of_min_moves_entail_wit_4_1 : min_moves_entail_wit_4_1 (programVariables := programVariables)
  proof_of_min_moves_entail_wit_4_2 : min_moves_entail_wit_4_2 (programVariables := programVariables)
  proof_of_min_moves_return_wit_1 : min_moves_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.NOIP.y2002.P1031.P1031_goal
