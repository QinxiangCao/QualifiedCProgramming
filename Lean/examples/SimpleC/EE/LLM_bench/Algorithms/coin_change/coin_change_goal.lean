import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program
import SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program
open SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance coin_change_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def coinChange_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) ,
forall (PreH1 : ((0 : Int) <= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : ((0 : Int) <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) coins_l)) ,
  (intArray.undef_full ( &( "dp" ) ) 100001)
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** (intArray.full coins coinsSize coins_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def coinChange_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) ,
forall (PreH1 : ((0 : Int) <= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : ((0 : Int) <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) coins_l)) ,
  (intArray.undef_full ( &( "dp" ) ) 100001)
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** (intArray.full coins coinsSize coins_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def coinChange_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) ,
forall (PreH1 : ((0 : Int) <= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : ((0 : Int) <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) coins_l)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (((( &( "dp" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg ( &( "dp" ) ) 1 100001)
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** (intArray.full coins coinsSize coins_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def coinChange_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (j : Int) ,
forall (PreH1 : (j <= amount)) (PreH2 : ((0 : Int) <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpPrefixZeroed dp_l j)) ,
  ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) j dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) j (amount + 1))
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def coinChange_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (j : Int) ,
forall (PreH1 : (j <= amount)) (PreH2 : ((0 : Int) <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpPrefixZeroed dp_l j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) (amount + 1))
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def coinChange_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (j : Int) ,
forall (PreH1 : (j <= amount)) (PreH2 : ((0 : Int) <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpPrefixZeroed dp_l j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) (amount + 1))
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def coinChange_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (j : Int) ,
forall (PreH1 : (j > amount)) (PreH2 : ((0 : Int) <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpPrefixZeroed dp_l j)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) j dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) j (amount + 1))
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def coinChange_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : (j <= amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH7 : (coin = (Znth i coins_l (0 : Int)))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1))) (PreH12 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ ((j - coin) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - coin)) ”

noncomputable def coinChange_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : (j <= amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH7 : (coin = (Znth i coins_l (0 : Int)))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1))) (PreH12 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def coinChange_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : ((Znth (j - coin) dp_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (coin = (Znth i coins_l (0 : Int)))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1))) (PreH13 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def coinChange_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : ((Znth (j - coin) dp_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (coin = (Znth i coins_l (0 : Int)))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1))) (PreH13 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) ((@replace_Znth Int) (j) (1) (dp_l)))
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def coinChange_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : ((Znth (j - coin) dp_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (coin = (Znth i coins_l (0 : Int)))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1))) (PreH13 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) ((@replace_Znth Int) (j) (1) (dp_l)))
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def coinChange_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : ((Znth (j - coin) dp_l (0 : Int)) = (0 : Int))) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (coin = (Znth i coins_l (0 : Int)))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1))) (PreH13 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def coinChange_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : ((Znth (j - coin) dp_l (0 : Int)) = (0 : Int))) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (coin = (Znth i coins_l (0 : Int)))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1))) (PreH13 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def coinChange_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : (j > amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH7 : (coin = (Znth i coins_l (0 : Int)))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1))) (PreH12 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def coinChange_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : (j > amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH7 : (coin = (Znth i coins_l (0 : Int)))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1))) (PreH12 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def coinChange_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i coins_l (0 : Int)) > amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : ((0 : Int) <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH9 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1))) ,
  (intArray.full coins coinsSize coins_l)
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def coinChange_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i coins_l (0 : Int)) > amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : ((0 : Int) <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH9 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1))) ,
  (intArray.full coins coinsSize coins_l)
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def coinChange_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : ((0 : Int) <= res)) (PreH2 : (res <= amount)) (PreH3 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH4 : (NoReachableAbove coins_l amount res)) ,
  ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "res" ) )) # Int |-> (res))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def coinChange_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : (res > (0 : Int))) (PreH2 : ((0 : Int) <= res)) (PreH3 : (res <= amount)) (PreH4 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH5 : (NoReachableAbove coins_l amount res)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "res" ) )) # Int |-> (res))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def coinChange_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : ((Znth res dp_l (0 : Int)) = (0 : Int))) (PreH2 : (res > (0 : Int))) (PreH3 : ((0 : Int) <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH6 : (NoReachableAbove coins_l amount res)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "res" ) )) # Int |-> (res))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ ((res - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (res - 1)) ”

noncomputable def coinChange_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : ((Znth res dp_l (0 : Int)) = (0 : Int))) (PreH2 : (res > (0 : Int))) (PreH3 : ((0 : Int) <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH6 : (NoReachableAbove coins_l amount res)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** ((( &( "coins" ) )) # Ptr |-> (coins))
  ** ((( &( "coinsSize" ) )) # Int |-> (coinsSize))
  ** ((( &( "amount" ) )) # Int |-> (amount))
  ** ((( &( "res" ) )) # Int |-> (res))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def coinChange_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) ,
forall (PreH1 : ((0 : Int) <= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : ((0 : Int) <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) coins_l)) ,
  (((( &( "dp" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg ( &( "dp" ) ) 1 100001)
  ** (intArray.full coins coinsSize coins_l)
|--
  EX dp_l : (List Int),
  “ ((0 : Int) <= coinsSize) ” &&
  “ (coinsSize <= 100000) ” &&
  “ (amount <= 100000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (amount + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l) ” &&
  “ (DpPrefixZeroed dp_l 1) ”
  &&  (intArray.full coins coinsSize coins_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) 1 dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) 1 (amount + 1))
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
) ∨
(
forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) ,
forall (PreH1 : (1 <= INT_MAX)) (PreH2 : (1 >= INT_MIN)) (PreH3 : ((0 : Int) <= coinsSize)) (PreH4 : (coinsSize <= 100000)) (PreH5 : ((0 : Int) <= amount)) (PreH6 : (amount <= 100000)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) coins_l)) ,
  (((( &( "dp" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
|--
  EX dp_l : (List Int),
  “ ((0 : Int) <= coinsSize) ” &&
  “ (coinsSize <= 100000) ” &&
  “ (amount <= 100000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (amount + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l) ” &&
  “ (DpPrefixZeroed dp_l 1) ”
  &&  (intArray.seg ( &( "dp" ) ) (0 : Int) 1 dp_l)
)

noncomputable def coinChange_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (j : Int) ,
forall (PreH1 : (j <= amount)) (PreH2 : ((0 : Int) <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpPrefixZeroed dp_l j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) (amount + 1))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  EX dp_l_2 : (List Int),
  “ ((0 : Int) <= coinsSize) ” &&
  “ (coinsSize <= 100000) ” &&
  “ (amount <= 100000) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (amount + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l) ” &&
  “ (DpPrefixZeroed dp_l_2 (j + 1)) ”
  &&  (intArray.full coins coinsSize coins_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) (amount + 1))
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
) ∨
(
forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (j : Int) ,
forall (PreH1 : (j <= amount)) (PreH2 : ((0 : Int) <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpPrefixZeroed dp_l j)) ,
  TT && emp 
|--
  “ (DpPrefixZeroed (dp_l ++ ((0 : Int) :: (@List.nil Int))) (j + 1)) ”
  &&  emp
)

noncomputable def coinChange_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (j : Int) ,
forall (PreH1 : (j <= amount)) (PreH2 : ((0 : Int) <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpPrefixZeroed dp_l j)) ,
  (DpPrefixZeroed (dp_l ++ ((0 : Int) :: (@List.nil Int))) (j + 1))

noncomputable def coinChange_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (j : Int) ,
forall (PreH1 : (j > amount)) (PreH2 : ((0 : Int) <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpPrefixZeroed dp_l j)) ,
  (intArray.full coins coinsSize coins_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) j dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) j (amount + 1))
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  EX dp_l_2 : (List Int),
  “ (coinsSize <= 100000) ” &&
  “ ((0 : Int) <= amount) ” &&
  “ (amount <= 100000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= coinsSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l) ” &&
  “ (DpReachableTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (coins_l)) dp_l_2 (amount + 1)) ”
  &&  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
) ∨
(
forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (j : Int) ,
forall (PreH1 : (j > amount)) (PreH2 : ((0 : Int) <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpPrefixZeroed dp_l j)) ,
  TT && emp 
|--
  “ (DpReachableTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (coins_l)) dp_l (amount + 1)) ”
  &&  emp
)

noncomputable def coinChange_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (j : Int) ,
forall (PreH1 : (j > amount)) (PreH2 : ((0 : Int) <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpPrefixZeroed dp_l j)) ,
  (DpReachableTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (coins_l)) dp_l (amount + 1))

noncomputable def coinChange_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i coins_l (0 : Int)) <= amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : ((0 : Int) <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH9 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1))) ,
  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  EX dp_l_2 : (List Int),
  “ (coinsSize <= 100000) ” &&
  “ (amount <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < coinsSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l) ” &&
  “ ((Znth i coins_l (0 : Int)) = (Znth i coins_l (0 : Int))) ” &&
  “ (1 <= (Znth i coins_l (0 : Int))) ” &&
  “ ((Znth i coins_l (0 : Int)) <= amount) ” &&
  “ ((Znth i coins_l (0 : Int)) <= (Znth i coins_l (0 : Int))) ” &&
  “ ((Znth i coins_l (0 : Int)) <= (amount + 1)) ” &&
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) (Znth i coins_l (0 : Int)) dp_l_2 (Znth i coins_l (0 : Int)) amount) ”
  &&  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
) ∨
(
forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i coins_l (0 : Int)) <= amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : ((0 : Int) <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH9 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1))) ,
  TT && emp 
|--
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) (Znth i coins_l (0 : Int)) dp_l (Znth i coins_l (0 : Int)) amount) ” &&
  “ (1 <= (Znth i coins_l (0 : Int))) ”
  &&  emp
)

noncomputable def coinChange_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i coins_l (0 : Int)) <= amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : ((0 : Int) <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH9 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1))) ,
  (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) (Znth i coins_l (0 : Int)) dp_l (Znth i coins_l (0 : Int)) amount)

noncomputable def coinChange_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i coins_l (0 : Int)) <= amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : ((0 : Int) <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH9 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1))) ,
  (1 <= (Znth i coins_l (0 : Int)))

noncomputable def coinChange_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : ((Znth (j - coin) dp_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (coin = (Znth i coins_l (0 : Int)))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1))) (PreH13 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) ((@replace_Znth Int) (j) (1) (dp_l)))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  EX dp_l_2 : (List Int),
  “ (coinsSize <= 100000) ” &&
  “ (amount <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < coinsSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l) ” &&
  “ (coin = (Znth i coins_l (0 : Int))) ” &&
  “ (1 <= coin) ” &&
  “ (coin <= amount) ” &&
  “ (coin <= (j + 1)) ” &&
  “ ((j + 1) <= (amount + 1)) ” &&
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l_2 (j + 1) amount) ”
  &&  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
) ∨
(
forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : ((Znth (j - coin) dp_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (coin = (Znth i coins_l (0 : Int)))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1))) (PreH13 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  TT && emp 
|--
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin ((@replace_Znth Int) (j) (1) (dp_l)) (j + 1) amount) ”
  &&  emp
)

noncomputable def coinChange_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : ((Znth (j - coin) dp_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (coin = (Znth i coins_l (0 : Int)))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1))) (PreH13 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin ((@replace_Znth Int) (j) (1) (dp_l)) (j + 1) amount)

noncomputable def coinChange_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : ((Znth (j - coin) dp_l (0 : Int)) = (0 : Int))) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (coin = (Znth i coins_l (0 : Int)))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1))) (PreH13 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  EX dp_l_2 : (List Int),
  “ (coinsSize <= 100000) ” &&
  “ (amount <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < coinsSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l) ” &&
  “ (coin = (Znth i coins_l (0 : Int))) ” &&
  “ (1 <= coin) ” &&
  “ (coin <= amount) ” &&
  “ (coin <= (j + 1)) ” &&
  “ ((j + 1) <= (amount + 1)) ” &&
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l_2 (j + 1) amount) ”
  &&  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
) ∨
(
forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : ((Znth (j - coin) dp_l (0 : Int)) = (0 : Int))) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (coin = (Znth i coins_l (0 : Int)))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1))) (PreH13 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  TT && emp 
|--
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l (j + 1) amount) ”
  &&  emp
)

noncomputable def coinChange_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : ((Znth (j - coin) dp_l (0 : Int)) = (0 : Int))) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (coin = (Znth i coins_l (0 : Int)))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1))) (PreH13 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l (j + 1) amount)

noncomputable def coinChange_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : (j > amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH7 : (coin = (Znth i coins_l (0 : Int)))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1))) (PreH12 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  EX dp_l_2 : (List Int),
  “ (coinsSize <= 100000) ” &&
  “ ((0 : Int) <= amount) ” &&
  “ (amount <= 100000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= coinsSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l) ” &&
  “ (DpReachableTable ((@sublist Int) ((0 : Int)) ((i + 1)) (coins_l)) dp_l_2 (amount + 1)) ”
  &&  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
) ∨
(
forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : (j > amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH7 : (coin = (Znth i coins_l (0 : Int)))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1))) (PreH12 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  TT && emp 
|--
  “ (DpReachableTable ((@sublist Int) ((0 : Int)) ((i + 1)) (coins_l)) dp_l (amount + 1)) ”
  &&  emp
)

noncomputable def coinChange_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : (j > amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH7 : (coin = (Znth i coins_l (0 : Int)))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1))) (PreH12 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  (DpReachableTable ((@sublist Int) ((0 : Int)) ((i + 1)) (coins_l)) dp_l (amount + 1))

noncomputable def coinChange_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i coins_l (0 : Int)) > amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : ((0 : Int) <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH9 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1))) ,
  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  EX dp_l_2 : (List Int),
  “ (coinsSize <= 100000) ” &&
  “ ((0 : Int) <= amount) ” &&
  “ (amount <= 100000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= coinsSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l) ” &&
  “ (DpReachableTable ((@sublist Int) ((0 : Int)) ((i + 1)) (coins_l)) dp_l_2 (amount + 1)) ”
  &&  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
) ∨
(
forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i coins_l (0 : Int)) > amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : ((0 : Int) <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH9 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1))) ,
  TT && emp 
|--
  “ (DpReachableTable ((@sublist Int) ((0 : Int)) ((i + 1)) (coins_l)) dp_l (amount + 1)) ”
  &&  emp
)

noncomputable def coinChange_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i coins_l (0 : Int)) > amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : ((0 : Int) <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH9 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1))) ,
  (DpReachableTable ((@sublist Int) ((0 : Int)) ((i + 1)) (coins_l)) dp_l (amount + 1))

noncomputable def coinChange_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : ((0 : Int) <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1))) ,
  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  EX dp_l_2 : (List Int),
  “ ((0 : Int) <= amount) ” &&
  “ (amount <= amount) ” &&
  “ (DpReachableTable coins_l dp_l_2 (amount + 1)) ” &&
  “ (NoReachableAbove coins_l amount amount) ”
  &&  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
) ∨
(
forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : ((0 : Int) <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1))) ,
  TT && emp 
|--
  “ (NoReachableAbove coins_l amount amount) ” &&
  “ (DpReachableTable coins_l dp_l (amount + 1)) ”
  &&  emp
)

noncomputable def coinChange_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : ((0 : Int) <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1))) ,
  (NoReachableAbove coins_l amount amount)

noncomputable def coinChange_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : ((0 : Int) <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1))) ,
  (DpReachableTable coins_l dp_l (amount + 1))

noncomputable def coinChange_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : ((Znth res dp_l (0 : Int)) = (0 : Int))) (PreH2 : (res > (0 : Int))) (PreH3 : ((0 : Int) <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH6 : (NoReachableAbove coins_l amount res)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  EX dp_l_2 : (List Int),
  “ ((0 : Int) <= (res - 1)) ” &&
  “ ((res - 1) <= amount) ” &&
  “ (DpReachableTable coins_l dp_l_2 (amount + 1)) ” &&
  “ (NoReachableAbove coins_l amount (res - 1)) ”
  &&  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
) ∨
(
forall (coins_l : (List Int)) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : ((Znth res dp_l (0 : Int)) = (0 : Int))) (PreH2 : (res > (0 : Int))) (PreH3 : ((0 : Int) <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH6 : (NoReachableAbove coins_l amount res)) ,
  TT && emp 
|--
  “ (NoReachableAbove coins_l amount (res - 1)) ”
  &&  emp
)

noncomputable def coinChange_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : ((Znth res dp_l (0 : Int)) = (0 : Int))) (PreH2 : (res > (0 : Int))) (PreH3 : ((0 : Int) <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH6 : (NoReachableAbove coins_l amount res)) ,
  (NoReachableAbove coins_l amount (res - 1))

noncomputable def coinChange_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : (res <= (0 : Int))) (PreH2 : ((0 : Int) <= res)) (PreH3 : (res <= amount)) (PreH4 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH5 : (NoReachableAbove coins_l amount res)) ,
  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (MaxReachableAmount coins_l amount res) ”
  &&  (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_full ( &( "dp" ) ) 100001)
) ∨
(
forall (coins_l : (List Int)) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : (res <= (0 : Int))) (PreH2 : ((0 : Int) <= res)) (PreH3 : (res <= amount)) (PreH4 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH5 : (NoReachableAbove coins_l amount res)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (MaxReachableAmount coins_l amount res) ”
  &&  (intArray.undef_full ( &( "dp" ) ) 100001)
)

noncomputable def coinChange_entail_wit_9_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : (res <= (0 : Int))) (PreH2 : ((0 : Int) <= res)) (PreH3 : (res <= amount)) (PreH4 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH5 : (NoReachableAbove coins_l amount res)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (MaxReachableAmount coins_l amount res) ”

noncomputable def coinChange_entail_wit_9_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : (res <= (0 : Int))) (PreH2 : ((0 : Int) <= res)) (PreH3 : (res <= amount)) (PreH4 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH5 : (NoReachableAbove coins_l amount res)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  (intArray.undef_full ( &( "dp" ) ) 100001)

noncomputable def coinChange_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : ((Znth res dp_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (res > (0 : Int))) (PreH3 : ((0 : Int) <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH6 : (NoReachableAbove coins_l amount res)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (MaxReachableAmount coins_l amount res) ”
  &&  (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_full ( &( "dp" ) ) 100001)
) ∨
(
forall (coins_l : (List Int)) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : ((Znth res dp_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (res > (0 : Int))) (PreH3 : ((0 : Int) <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH6 : (NoReachableAbove coins_l amount res)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (MaxReachableAmount coins_l amount res) ”
  &&  (intArray.undef_full ( &( "dp" ) ) 100001)
)

noncomputable def coinChange_entail_wit_9_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : ((Znth res dp_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (res > (0 : Int))) (PreH3 : ((0 : Int) <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH6 : (NoReachableAbove coins_l amount res)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (MaxReachableAmount coins_l amount res) ”

noncomputable def coinChange_entail_wit_9_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : ((Znth res dp_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (res > (0 : Int))) (PreH3 : ((0 : Int) <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH6 : (NoReachableAbove coins_l amount res)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  (intArray.undef_full ( &( "dp" ) ) 100001)

noncomputable def coinChange_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (res : Int) ,
forall (PreH1 : (MaxReachableAmount coins_l amount res)) ,
  (intArray.full coins coinsSize coins_l)
|--
  “ (MaxReachableAmount coins_l amount res) ”
  &&  (intArray.full coins coinsSize coins_l)

noncomputable def coinChange_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) ,
forall (PreH1 : ((0 : Int) <= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : ((0 : Int) <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) coins_l)) ,
  (intArray.undef_full ( &( "dp" ) ) 100001)
  ** (intArray.full coins coinsSize coins_l)
|--
  “ ((0 : Int) <= coinsSize) ” &&
  “ (coinsSize <= 100000) ” &&
  “ ((0 : Int) <= amount) ” &&
  “ (amount <= 100000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) coins_l) ”
  &&  (((( &( "dp" ) ) + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp" ) ) 1 100001)
  ** (intArray.full coins coinsSize coins_l)

noncomputable def coinChange_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (j : Int) ,
forall (PreH1 : (j <= amount)) (PreH2 : ((0 : Int) <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpPrefixZeroed dp_l j)) ,
  (intArray.full coins coinsSize coins_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) j dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) j (amount + 1))
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (j <= amount) ” &&
  “ ((0 : Int) <= coinsSize) ” &&
  “ (coinsSize <= 100000) ” &&
  “ (amount <= 100000) ” &&
  “ (1 <= j) ” &&
  “ (j <= (amount + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l) ” &&
  “ (DpPrefixZeroed dp_l j) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) (amount + 1))
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) j dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)

noncomputable def coinChange_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : ((0 : Int) <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1))) ,
  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (i < coinsSize) ” &&
  “ (coinsSize <= 100000) ” &&
  “ ((0 : Int) <= amount) ” &&
  “ (amount <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= coinsSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l) ” &&
  “ (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_l)) dp_l (amount + 1)) ”
  &&  (((coins + (i * sizeof(INT)))) # Int |-> ((Znth i coins_l (0 : Int))))
  ** (intArray.missing_i coins i (0 : Int) coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)

noncomputable def coinChange_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : (j <= amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH7 : (coin = (Znth i coins_l (0 : Int)))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1))) (PreH12 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (j <= amount) ” &&
  “ (coinsSize <= 100000) ” &&
  “ (amount <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < coinsSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l) ” &&
  “ (coin = (Znth i coins_l (0 : Int))) ” &&
  “ (1 <= coin) ” &&
  “ (coin <= amount) ” &&
  “ (coin <= j) ” &&
  “ (j <= (amount + 1)) ” &&
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount) ”
  &&  (((( &( "dp" ) ) + ((j - coin) * sizeof(INT)))) # Int |-> ((Znth (j - coin) dp_l (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) (j - coin) (0 : Int) (amount + 1) dp_l)
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)

noncomputable def coinChange_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (i : Int) (coin : Int) (j : Int) ,
forall (PreH1 : ((Znth (j - coin) dp_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l)) (PreH8 : (coin = (Znth i coins_l (0 : Int)))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1))) (PreH13 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount)) ,
  (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ ((Znth (j - coin) dp_l (0 : Int)) ≠ (0 : Int)) ” &&
  “ (j <= amount) ” &&
  “ (coinsSize <= 100000) ” &&
  “ (amount <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < coinsSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_l) ” &&
  “ (coin = (Znth i coins_l (0 : Int))) ” &&
  “ (1 <= coin) ” &&
  “ (coin <= amount) ” &&
  “ (coin <= j) ” &&
  “ (j <= (amount + 1)) ” &&
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_l)) coin dp_l j amount) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "dp" ) ) j (0 : Int) (amount + 1) dp_l)
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)

noncomputable def coinChange_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coins_l : (List Int)) (coins : Int) (coinsSize : Int) (amount : Int) (dp_l : (List Int)) (res : Int) ,
forall (PreH1 : (res > (0 : Int))) (PreH2 : ((0 : Int) <= res)) (PreH3 : (res <= amount)) (PreH4 : (DpReachableTable coins_l dp_l (amount + 1))) (PreH5 : (NoReachableAbove coins_l amount res)) ,
  (intArray.full coins coinsSize coins_l)
  ** (intArray.full ( &( "dp" ) ) (amount + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)
|--
  “ (res > (0 : Int)) ” &&
  “ ((0 : Int) <= res) ” &&
  “ (res <= amount) ” &&
  “ (DpReachableTable coins_l dp_l (amount + 1)) ” &&
  “ (NoReachableAbove coins_l amount res) ”
  &&  (((( &( "dp" ) ) + (res * sizeof(INT)))) # Int |-> ((Znth res dp_l (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) res (0 : Int) (amount + 1) dp_l)
  ** (intArray.full coins coinsSize coins_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (amount + 1) 100001)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_coinChange_safety_wit_1 : coinChange_safety_wit_1 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_2 : coinChange_safety_wit_2 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_3 : coinChange_safety_wit_3 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_4 : coinChange_safety_wit_4 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_5 : coinChange_safety_wit_5 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_6 : coinChange_safety_wit_6 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_7 : coinChange_safety_wit_7 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_8 : coinChange_safety_wit_8 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_9 : coinChange_safety_wit_9 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_10 : coinChange_safety_wit_10 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_11 : coinChange_safety_wit_11 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_12 : coinChange_safety_wit_12 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_13 : coinChange_safety_wit_13 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_14 : coinChange_safety_wit_14 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_15 : coinChange_safety_wit_15 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_16 : coinChange_safety_wit_16 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_17 : coinChange_safety_wit_17 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_18 : coinChange_safety_wit_18 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_19 : coinChange_safety_wit_19 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_20 : coinChange_safety_wit_20 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_21 : coinChange_safety_wit_21 (programVariables := programVariables)
  proof_of_coinChange_safety_wit_22 : coinChange_safety_wit_22 (programVariables := programVariables)
  proof_of_coinChange_return_wit_1 : coinChange_return_wit_1 (programVariables := programVariables)
  proof_of_coinChange_partial_solve_wit_1 : coinChange_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_coinChange_partial_solve_wit_2 : coinChange_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_coinChange_partial_solve_wit_3 : coinChange_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_coinChange_partial_solve_wit_4 : coinChange_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_coinChange_partial_solve_wit_5 : coinChange_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_coinChange_partial_solve_wit_6 : coinChange_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_coinChange_entail_wit_1 : coinChange_entail_wit_1 (programVariables := programVariables)
  proof_of_coinChange_entail_wit_2 : coinChange_entail_wit_2 (programVariables := programVariables)
  proof_of_coinChange_entail_wit_3 : coinChange_entail_wit_3 (programVariables := programVariables)
  proof_of_coinChange_entail_wit_4 : coinChange_entail_wit_4 (programVariables := programVariables)
  proof_of_coinChange_entail_wit_5_1 : coinChange_entail_wit_5_1 (programVariables := programVariables)
  proof_of_coinChange_entail_wit_5_2 : coinChange_entail_wit_5_2 (programVariables := programVariables)
  proof_of_coinChange_entail_wit_6_1 : coinChange_entail_wit_6_1 (programVariables := programVariables)
  proof_of_coinChange_entail_wit_6_2 : coinChange_entail_wit_6_2 (programVariables := programVariables)
  proof_of_coinChange_entail_wit_7 : coinChange_entail_wit_7 (programVariables := programVariables)
  proof_of_coinChange_entail_wit_8 : coinChange_entail_wit_8 (programVariables := programVariables)
  proof_of_coinChange_entail_wit_9_1 : coinChange_entail_wit_9_1 (programVariables := programVariables)
  proof_of_coinChange_entail_wit_9_2 : coinChange_entail_wit_9_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_goal
