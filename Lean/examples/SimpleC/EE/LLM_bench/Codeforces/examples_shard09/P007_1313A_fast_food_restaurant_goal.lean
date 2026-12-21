import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P007_1313A_fast_food_restaurant_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 10)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 10)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 10)) ,
  ((( &( "best" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 10)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 10)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 10)) ,
  ((( &( "fam" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 10)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 10)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 10)) (PreH7 : ((0 : Int) <= fam)) (PreH8 : (fam <= 128)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= 7)) (PreH11 : (BestBeforeMaskByBits a b c fam best)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (128 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 128) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : (fam < 128)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam <= 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) ,
  ((( &( "cnt" ) )) # Int |->_)
  ** (intArray.full ( &( "need" ) ) 3 ((@repeat_Z Int) ((0 : Int)) (3)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : (fam < 128)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam <= 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : (fam < 128)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam <= 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : (fam < 128)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam <= 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : (fam < 128)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam <= 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) ,
  ((( &( "s" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full ( &( "need" ) ) 3 ((@repeat_Z Int) ((0 : Int)) (3)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 10)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 10)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 10)) (PreH7 : ((0 : Int) <= fam)) (PreH8 : (fam < 128)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= 7)) (PreH11 : (BestBeforeMaskByBits a b c fam best)) (PreH12 : (1 <= s)) (PreH13 : (s <= 8)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= 7)) (PreH16 : ((0 : Int) <= need_a)) (PreH17 : (need_a <= 4)) (PreH18 : ((0 : Int) <= need_b)) (PreH19 : (need_b <= 4)) (PreH20 : ((0 : Int) <= need_c)) (PreH21 : (need_c <= 4)) (PreH22 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ (7 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 7) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((Z.shiftl 1 (s - 1)) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 (s - 1))) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((s - 1) <= 31) ” &&
  “ ((0 : Int) <= (s - 1)) ”
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((Z.shiftl 1 (s - 1)) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 (s - 1))) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((s - 1) <= 31) ” &&
  “ ((0 : Int) <= (s - 1)) ”
)

noncomputable def solver_safety_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((Z.shiftl 1 (s - 1)) <= ((Z.pow (2) (31)) - 1)) ”

noncomputable def solver_safety_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 (s - 1))) ”

noncomputable def solver_safety_wit_10_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((0 : Int) <= 1) ”

noncomputable def solver_safety_wit_10_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((s - 1) <= 31) ”

noncomputable def solver_safety_wit_10_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((0 : Int) <= (s - 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((s - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s - 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((cnt + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cnt + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) ≠ (0 : Int))) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> ((cnt + 1)))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 10)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 10)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 10)) (PreH7 : ((0 : Int) <= fam)) (PreH8 : (fam < 128)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= 7)) (PreH11 : (BestBeforeMaskByBits a b c fam best)) (PreH12 : (1 <= s)) (PreH13 : (s <= 7)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= 7)) (PreH16 : ((0 : Int) <= d)) (PreH17 : (d <= 3)) (PreH18 : ((0 : Int) <= need_a)) (PreH19 : (need_a <= 4)) (PreH20 : ((0 : Int) <= need_b)) (PreH21 : (need_b <= 4)) (PreH22 : ((0 : Int) <= need_c)) (PreH23 : (need_c <= 4)) (PreH24 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((Z.shiftl 1 d) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 d)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (d <= 31) ” &&
  “ ((0 : Int) <= d) ”
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((Z.shiftl 1 d) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 d)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (d <= 31) ” &&
  “ ((0 : Int) <= d) ”
)

noncomputable def solver_safety_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((Z.shiftl 1 d) <= ((Z.pow (2) (31)) - 1)) ”

noncomputable def solver_safety_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 d)) ”

noncomputable def solver_safety_wit_18_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((0 : Int) <= 1) ”

noncomputable def solver_safety_wit_18_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ (d <= 31) ”

noncomputable def solver_safety_wit_18_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((0 : Int) <= d) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1)) ”
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_20_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ ((INT_MIN) <= ((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  (intArray.full ( &( "need" ) ) 3 ((@replace_Znth Int) (d) (((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1)) ((need_a :: (need_b :: (need_c :: (@List.nil Int)))))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ ((d + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d + 1)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  (intArray.full ( &( "need" ) ) 3 ((@replace_Znth Int) (d) (((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1)) ((need_a :: (need_b :: (need_c :: (@List.nil Int)))))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) = (0 : Int))) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((d + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d + 1)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) = (0 : Int))) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d >= 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((s + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + 1)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d >= 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) = (0 : Int))) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((s + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + 1)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) = (0 : Int))) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s > 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_a <= a)) (PreH2 : (s > 7)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 10)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 10)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 10)) (PreH9 : ((0 : Int) <= fam)) (PreH10 : (fam < 128)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= 7)) (PreH13 : (BestBeforeMaskByBits a b c fam best)) (PreH14 : (1 <= s)) (PreH15 : (s <= 8)) (PreH16 : ((0 : Int) <= cnt)) (PreH17 : (cnt <= 7)) (PreH18 : ((0 : Int) <= need_a)) (PreH19 : (need_a <= 4)) (PreH20 : ((0 : Int) <= need_b)) (PreH21 : (need_b <= 4)) (PreH22 : ((0 : Int) <= need_c)) (PreH23 : (need_c <= 4)) (PreH24 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  (intArray.full ( &( "need" ) ) 3 ((@replace_Znth Int) ((0 : Int)) (need_a) ((need_a :: (need_b :: (need_c :: (@List.nil Int)))))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_b <= b)) (PreH2 : (need_a <= a)) (PreH3 : (s > 7)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 10)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 10)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 10)) (PreH10 : ((0 : Int) <= fam)) (PreH11 : (fam < 128)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 7)) (PreH14 : (BestBeforeMaskByBits a b c fam best)) (PreH15 : (1 <= s)) (PreH16 : (s <= 8)) (PreH17 : ((0 : Int) <= cnt)) (PreH18 : (cnt <= 7)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  (intArray.full ( &( "need" ) ) 3 ((@replace_Znth Int) (1) (need_b) (((@replace_Znth Int) ((0 : Int)) (need_a) ((need_a :: (need_b :: (need_c :: (@List.nil Int)))))))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (cnt > best)) (PreH2 : (need_c <= c)) (PreH3 : (need_b <= b)) (PreH4 : (need_a <= a)) (PreH5 : (s > 7)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 10)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 10)) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= 10)) (PreH12 : ((0 : Int) <= fam)) (PreH13 : (fam < 128)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 7)) (PreH16 : (BestBeforeMaskByBits a b c fam best)) (PreH17 : (1 <= s)) (PreH18 : (s <= 8)) (PreH19 : ((0 : Int) <= cnt)) (PreH20 : (cnt <= 7)) (PreH21 : ((0 : Int) <= need_a)) (PreH22 : (need_a <= 4)) (PreH23 : ((0 : Int) <= need_b)) (PreH24 : (need_b <= 4)) (PreH25 : ((0 : Int) <= need_c)) (PreH26 : (need_c <= 4)) (PreH27 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (cnt))
|--
  “ ((fam + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (fam + 1)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (cnt > best)) (PreH2 : (need_c <= c)) (PreH3 : (need_b <= b)) (PreH4 : (need_a <= a)) (PreH5 : (s > 7)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 10)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 10)) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= 10)) (PreH12 : ((0 : Int) <= fam)) (PreH13 : (fam < 128)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 7)) (PreH16 : (BestBeforeMaskByBits a b c fam best)) (PreH17 : (1 <= s)) (PreH18 : (s <= 8)) (PreH19 : ((0 : Int) <= cnt)) (PreH20 : (cnt <= 7)) (PreH21 : ((0 : Int) <= need_a)) (PreH22 : (need_a <= 4)) (PreH23 : ((0 : Int) <= need_b)) (PreH24 : (need_b <= 4)) (PreH25 : ((0 : Int) <= need_c)) (PreH26 : (need_c <= 4)) (PreH27 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (cnt))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_c > c)) (PreH2 : (need_b <= b)) (PreH3 : (need_a <= a)) (PreH4 : (s > 7)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 10)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 10)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 10)) (PreH11 : ((0 : Int) <= fam)) (PreH12 : (fam < 128)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7)) (PreH15 : (BestBeforeMaskByBits a b c fam best)) (PreH16 : (1 <= s)) (PreH17 : (s <= 8)) (PreH18 : ((0 : Int) <= cnt)) (PreH19 : (cnt <= 7)) (PreH20 : ((0 : Int) <= need_a)) (PreH21 : (need_a <= 4)) (PreH22 : ((0 : Int) <= need_b)) (PreH23 : (need_b <= 4)) (PreH24 : ((0 : Int) <= need_c)) (PreH25 : (need_c <= 4)) (PreH26 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((fam + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (fam + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_c > c)) (PreH2 : (need_b <= b)) (PreH3 : (need_a <= a)) (PreH4 : (s > 7)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 10)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 10)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 10)) (PreH11 : ((0 : Int) <= fam)) (PreH12 : (fam < 128)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7)) (PreH15 : (BestBeforeMaskByBits a b c fam best)) (PreH16 : (1 <= s)) (PreH17 : (s <= 8)) (PreH18 : ((0 : Int) <= cnt)) (PreH19 : (cnt <= 7)) (PreH20 : ((0 : Int) <= need_a)) (PreH21 : (need_a <= 4)) (PreH22 : ((0 : Int) <= need_b)) (PreH23 : (need_b <= 4)) (PreH24 : ((0 : Int) <= need_c)) (PreH25 : (need_c <= 4)) (PreH26 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_a > a)) (PreH2 : (s > 7)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 10)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 10)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 10)) (PreH9 : ((0 : Int) <= fam)) (PreH10 : (fam < 128)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= 7)) (PreH13 : (BestBeforeMaskByBits a b c fam best)) (PreH14 : (1 <= s)) (PreH15 : (s <= 8)) (PreH16 : ((0 : Int) <= cnt)) (PreH17 : (cnt <= 7)) (PreH18 : ((0 : Int) <= need_a)) (PreH19 : (need_a <= 4)) (PreH20 : ((0 : Int) <= need_b)) (PreH21 : (need_b <= 4)) (PreH22 : ((0 : Int) <= need_c)) (PreH23 : (need_c <= 4)) (PreH24 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((fam + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (fam + 1)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_a > a)) (PreH2 : (s > 7)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 10)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 10)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 10)) (PreH9 : ((0 : Int) <= fam)) (PreH10 : (fam < 128)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= 7)) (PreH13 : (BestBeforeMaskByBits a b c fam best)) (PreH14 : (1 <= s)) (PreH15 : (s <= 8)) (PreH16 : ((0 : Int) <= cnt)) (PreH17 : (cnt <= 7)) (PreH18 : ((0 : Int) <= need_a)) (PreH19 : (need_a <= 4)) (PreH20 : ((0 : Int) <= need_b)) (PreH21 : (need_b <= 4)) (PreH22 : ((0 : Int) <= need_c)) (PreH23 : (need_c <= 4)) (PreH24 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_b > b)) (PreH2 : (need_a <= a)) (PreH3 : (s > 7)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 10)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 10)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 10)) (PreH10 : ((0 : Int) <= fam)) (PreH11 : (fam < 128)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 7)) (PreH14 : (BestBeforeMaskByBits a b c fam best)) (PreH15 : (1 <= s)) (PreH16 : (s <= 8)) (PreH17 : ((0 : Int) <= cnt)) (PreH18 : (cnt <= 7)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((fam + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (fam + 1)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_b > b)) (PreH2 : (need_a <= a)) (PreH3 : (s > 7)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 10)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 10)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 10)) (PreH10 : ((0 : Int) <= fam)) (PreH11 : (fam < 128)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 7)) (PreH14 : (BestBeforeMaskByBits a b c fam best)) (PreH15 : (1 <= s)) (PreH16 : (s <= 8)) (PreH17 : ((0 : Int) <= cnt)) (PreH18 : (cnt <= 7)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (cnt <= best)) (PreH2 : (need_c <= c)) (PreH3 : (need_b <= b)) (PreH4 : (need_a <= a)) (PreH5 : (s > 7)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 10)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 10)) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= 10)) (PreH12 : ((0 : Int) <= fam)) (PreH13 : (fam < 128)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 7)) (PreH16 : (BestBeforeMaskByBits a b c fam best)) (PreH17 : (1 <= s)) (PreH18 : (s <= 8)) (PreH19 : ((0 : Int) <= cnt)) (PreH20 : (cnt <= 7)) (PreH21 : ((0 : Int) <= need_a)) (PreH22 : (need_a <= 4)) (PreH23 : ((0 : Int) <= need_b)) (PreH24 : (need_b <= 4)) (PreH25 : ((0 : Int) <= need_c)) (PreH26 : (need_c <= 4)) (PreH27 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((fam + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (fam + 1)) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (cnt <= best)) (PreH2 : (need_c <= c)) (PreH3 : (need_b <= b)) (PreH4 : (need_a <= a)) (PreH5 : (s > 7)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 10)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 10)) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= 10)) (PreH12 : ((0 : Int) <= fam)) (PreH13 : (fam < 128)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 7)) (PreH16 : (BestBeforeMaskByBits a b c fam best)) (PreH17 : (1 <= s)) (PreH18 : (s <= 8)) (PreH19 : ((0 : Int) <= cnt)) (PreH20 : (cnt <= 7)) (PreH21 : ((0 : Int) <= need_a)) (PreH22 : (need_a <= 4)) (PreH23 : ((0 : Int) <= need_b)) (PreH24 : (need_b <= 4)) (PreH25 : ((0 : Int) <= need_c)) (PreH26 : (need_c <= 4)) (PreH27 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 10)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 10)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 10)) ,
  TT && emp 
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 128) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 7) ” &&
  “ (BestBeforeMaskByBits a b c (0 : Int) (0 : Int)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 10)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 10)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 10)) ,
  TT && emp 
|--
  “ (BestBeforeMaskByBits a b c (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 10)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 10)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 10)) ,
  (BestBeforeMaskByBits a b c (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : (fam < 128)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam <= 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) ,
  (intArray.full ( &( "need" ) ) 3 ((@repeat_Z Int) ((0 : Int)) (3)))
|--
  EX need_a : Int, EX need_b : Int, EX need_c : Int,
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 8) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 7) ” &&
  “ ((0 : Int) <= need_a) ” &&
  “ (need_a <= 4) ” &&
  “ ((0 : Int) <= need_b) ” &&
  “ (need_b <= 4) ” &&
  “ ((0 : Int) <= need_c) ” &&
  “ (need_c <= 4) ” &&
  “ (FamilyPrefixByBits fam 1 (0 : Int) need_a need_b need_c) ”
  &&  (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
) ∨
(
forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : (fam < 128)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam <= 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) ,
  TT && emp 
|--
  EX need_a : Int, EX need_b : Int, EX need_c : Int,
  “ (((@repeat_Z Int) ((0 : Int)) (3)) = (need_a :: (need_b :: (need_c :: (@List.nil Int))))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 8) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 7) ” &&
  “ ((0 : Int) <= need_a) ” &&
  “ (need_a <= 4) ” &&
  “ ((0 : Int) <= need_b) ” &&
  “ (need_b <= 4) ” &&
  “ ((0 : Int) <= need_c) ” &&
  “ (need_c <= 4) ” &&
  “ (FamilyPrefixByBits fam 1 (0 : Int) need_a need_b need_c) ”
  &&  emp
)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) ≠ (0 : Int))) ,
  (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  EX need_a_2 : Int, EX need_b_2 : Int, EX need_c_2 : Int,
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= s) ” &&
  “ (s <= 7) ” &&
  “ (1 <= (cnt + 1)) ” &&
  “ ((cnt + 1) <= 7) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 3) ” &&
  “ ((0 : Int) <= need_a_2) ” &&
  “ (need_a_2 <= 4) ” &&
  “ ((0 : Int) <= need_b_2) ” &&
  “ (need_b_2 <= 4) ” &&
  “ ((0 : Int) <= need_c_2) ” &&
  “ (need_c_2 <= 4) ” &&
  “ (SelectedDishPrefixByBits fam s (0 : Int) (cnt + 1) need_a_2 need_b_2 need_c_2) ”
  &&  (intArray.full ( &( "need" ) ) 3 (need_a_2 :: (need_b_2 :: (need_c_2 :: (@List.nil Int)))))
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (SelectedDishPrefixByBits fam s (0 : Int) (cnt + 1) need_a need_b need_c) ” &&
  “ ((cnt + 1) <= 7) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) ≠ (0 : Int))) ,
  (SelectedDishPrefixByBits fam s (0 : Int) (cnt + 1) need_a need_b need_c)

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) ≠ (0 : Int))) ,
  ((cnt + 1) <= 7)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  (intArray.full ( &( "need" ) ) 3 ((@replace_Znth Int) (d) (((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1)) ((need_a :: (need_b :: (need_c :: (@List.nil Int)))))))
|--
  EX need_a_2 : Int, EX need_b_2 : Int, EX need_c_2 : Int,
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= s) ” &&
  “ (s <= 7) ” &&
  “ (1 <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ ((0 : Int) <= (d + 1)) ” &&
  “ ((d + 1) <= 3) ” &&
  “ ((0 : Int) <= need_a_2) ” &&
  “ (need_a_2 <= 4) ” &&
  “ ((0 : Int) <= need_b_2) ” &&
  “ (need_b_2 <= 4) ” &&
  “ ((0 : Int) <= need_c_2) ” &&
  “ (need_c_2 <= 4) ” &&
  “ (SelectedDishPrefixByBits fam s (d + 1) cnt need_a_2 need_b_2 need_c_2) ”
  &&  (intArray.full ( &( "need" ) ) 3 (need_a_2 :: (need_b_2 :: (need_c_2 :: (@List.nil Int)))))
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  TT && emp 
|--
  EX need_a_2 : Int, EX need_b_2 : Int, EX need_c_2 : Int,
  “ (((@replace_Znth Int) (d) (((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1)) ((need_a :: (need_b :: (need_c :: (@List.nil Int)))))) = (need_a_2 :: (need_b_2 :: (need_c_2 :: (@List.nil Int))))) ” &&
  “ ((0 : Int) <= (d + 1)) ” &&
  “ ((d + 1) <= 3) ” &&
  “ ((0 : Int) <= need_a_2) ” &&
  “ (need_a_2 <= 4) ” &&
  “ ((0 : Int) <= need_b_2) ” &&
  “ (need_b_2 <= 4) ” &&
  “ ((0 : Int) <= need_c_2) ” &&
  “ (need_c_2 <= 4) ” &&
  “ (SelectedDishPrefixByBits fam s (d + 1) cnt need_a_2 need_b_2 need_c_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) = (0 : Int))) ,
  (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  EX need_a_2 : Int, EX need_b_2 : Int, EX need_c_2 : Int,
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= s) ” &&
  “ (s <= 7) ” &&
  “ (1 <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ ((0 : Int) <= (d + 1)) ” &&
  “ ((d + 1) <= 3) ” &&
  “ ((0 : Int) <= need_a_2) ” &&
  “ (need_a_2 <= 4) ” &&
  “ ((0 : Int) <= need_b_2) ” &&
  “ (need_b_2 <= 4) ” &&
  “ ((0 : Int) <= need_c_2) ” &&
  “ (need_c_2 <= 4) ” &&
  “ (SelectedDishPrefixByBits fam s (d + 1) cnt need_a_2 need_b_2 need_c_2) ”
  &&  (intArray.full ( &( "need" ) ) 3 (need_a_2 :: (need_b_2 :: (need_c_2 :: (@List.nil Int)))))
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) = (0 : Int))) ,
  TT && emp 
|--
  “ (SelectedDishPrefixByBits fam s (d + 1) cnt need_a need_b need_c) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) = (0 : Int))) ,
  (SelectedDishPrefixByBits fam s (d + 1) cnt need_a need_b need_c)

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d >= 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  EX need_a_2 : Int, EX need_b_2 : Int, EX need_c_2 : Int,
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= (s + 1)) ” &&
  “ ((s + 1) <= 8) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ ((0 : Int) <= need_a_2) ” &&
  “ (need_a_2 <= 4) ” &&
  “ ((0 : Int) <= need_b_2) ” &&
  “ (need_b_2 <= 4) ” &&
  “ ((0 : Int) <= need_c_2) ” &&
  “ (need_c_2 <= 4) ” &&
  “ (FamilyPrefixByBits fam (s + 1) cnt need_a_2 need_b_2 need_c_2) ”
  &&  (intArray.full ( &( "need" ) ) 3 (need_a_2 :: (need_b_2 :: (need_c_2 :: (@List.nil Int)))))
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d >= 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ (FamilyPrefixByBits fam (s + 1) cnt need_a need_b need_c) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d >= 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  (FamilyPrefixByBits fam (s + 1) cnt need_a need_b need_c)

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) = (0 : Int))) ,
  (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  EX need_a_2 : Int, EX need_b_2 : Int, EX need_c_2 : Int,
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= (s + 1)) ” &&
  “ ((s + 1) <= 8) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ ((0 : Int) <= need_a_2) ” &&
  “ (need_a_2 <= 4) ” &&
  “ ((0 : Int) <= need_b_2) ” &&
  “ (need_b_2 <= 4) ” &&
  “ ((0 : Int) <= need_c_2) ” &&
  “ (need_c_2 <= 4) ” &&
  “ (FamilyPrefixByBits fam (s + 1) cnt need_a_2 need_b_2 need_c_2) ”
  &&  (intArray.full ( &( "need" ) ) 3 (need_a_2 :: (need_b_2 :: (need_c_2 :: (@List.nil Int)))))
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) = (0 : Int))) ,
  TT && emp 
|--
  “ (FamilyPrefixByBits fam (s + 1) cnt need_a need_b need_c) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) = (0 : Int))) ,
  (FamilyPrefixByBits fam (s + 1) cnt need_a need_b need_c)

noncomputable def solver_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (cnt > best)) (PreH2 : (need_c <= c)) (PreH3 : (need_b <= b)) (PreH4 : (need_a <= a)) (PreH5 : (s > 7)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 10)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 10)) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= 10)) (PreH12 : ((0 : Int) <= fam)) (PreH13 : (fam < 128)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 7)) (PreH16 : (BestBeforeMaskByBits a b c fam best)) (PreH17 : (1 <= s)) (PreH18 : (s <= 8)) (PreH19 : ((0 : Int) <= cnt)) (PreH20 : (cnt <= 7)) (PreH21 : ((0 : Int) <= need_a)) (PreH22 : (need_a <= 4)) (PreH23 : ((0 : Int) <= need_b)) (PreH24 : (need_b <= 4)) (PreH25 : ((0 : Int) <= need_c)) (PreH26 : (need_c <= 4)) (PreH27 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= (fam + 1)) ” &&
  “ ((fam + 1) <= 128) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ (BestBeforeMaskByBits a b c (fam + 1) cnt) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (cnt > best)) (PreH2 : (need_c <= c)) (PreH3 : (need_b <= b)) (PreH4 : (need_a <= a)) (PreH5 : (s > 7)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 10)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 10)) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= 10)) (PreH12 : ((0 : Int) <= fam)) (PreH13 : (fam < 128)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 7)) (PreH16 : (BestBeforeMaskByBits a b c fam best)) (PreH17 : (1 <= s)) (PreH18 : (s <= 8)) (PreH19 : ((0 : Int) <= cnt)) (PreH20 : (cnt <= 7)) (PreH21 : ((0 : Int) <= need_a)) (PreH22 : (need_a <= 4)) (PreH23 : ((0 : Int) <= need_b)) (PreH24 : (need_b <= 4)) (PreH25 : ((0 : Int) <= need_c)) (PreH26 : (need_c <= 4)) (PreH27 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ (BestBeforeMaskByBits a b c (fam + 1) cnt) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (cnt > best)) (PreH2 : (need_c <= c)) (PreH3 : (need_b <= b)) (PreH4 : (need_a <= a)) (PreH5 : (s > 7)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 10)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 10)) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= 10)) (PreH12 : ((0 : Int) <= fam)) (PreH13 : (fam < 128)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 7)) (PreH16 : (BestBeforeMaskByBits a b c fam best)) (PreH17 : (1 <= s)) (PreH18 : (s <= 8)) (PreH19 : ((0 : Int) <= cnt)) (PreH20 : (cnt <= 7)) (PreH21 : ((0 : Int) <= need_a)) (PreH22 : (need_a <= 4)) (PreH23 : ((0 : Int) <= need_b)) (PreH24 : (need_b <= 4)) (PreH25 : ((0 : Int) <= need_c)) (PreH26 : (need_c <= 4)) (PreH27 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  (BestBeforeMaskByBits a b c (fam + 1) cnt)

noncomputable def solver_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_c > c)) (PreH2 : (need_b <= b)) (PreH3 : (need_a <= a)) (PreH4 : (s > 7)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 10)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 10)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 10)) (PreH11 : ((0 : Int) <= fam)) (PreH12 : (fam < 128)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7)) (PreH15 : (BestBeforeMaskByBits a b c fam best)) (PreH16 : (1 <= s)) (PreH17 : (s <= 8)) (PreH18 : ((0 : Int) <= cnt)) (PreH19 : (cnt <= 7)) (PreH20 : ((0 : Int) <= need_a)) (PreH21 : (need_a <= 4)) (PreH22 : ((0 : Int) <= need_b)) (PreH23 : (need_b <= 4)) (PreH24 : ((0 : Int) <= need_c)) (PreH25 : (need_c <= 4)) (PreH26 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= (fam + 1)) ” &&
  “ ((fam + 1) <= 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_c > c)) (PreH2 : (need_b <= b)) (PreH3 : (need_a <= a)) (PreH4 : (s > 7)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 10)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 10)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 10)) (PreH11 : ((0 : Int) <= fam)) (PreH12 : (fam < 128)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7)) (PreH15 : (BestBeforeMaskByBits a b c fam best)) (PreH16 : (1 <= s)) (PreH17 : (s <= 8)) (PreH18 : ((0 : Int) <= cnt)) (PreH19 : (cnt <= 7)) (PreH20 : ((0 : Int) <= need_a)) (PreH21 : (need_a <= 4)) (PreH22 : ((0 : Int) <= need_b)) (PreH23 : (need_b <= 4)) (PreH24 : ((0 : Int) <= need_c)) (PreH25 : (need_c <= 4)) (PreH26 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_c > c)) (PreH2 : (need_b <= b)) (PreH3 : (need_a <= a)) (PreH4 : (s > 7)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 10)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 10)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 10)) (PreH11 : ((0 : Int) <= fam)) (PreH12 : (fam < 128)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7)) (PreH15 : (BestBeforeMaskByBits a b c fam best)) (PreH16 : (1 <= s)) (PreH17 : (s <= 8)) (PreH18 : ((0 : Int) <= cnt)) (PreH19 : (cnt <= 7)) (PreH20 : ((0 : Int) <= need_a)) (PreH21 : (need_a <= 4)) (PreH22 : ((0 : Int) <= need_b)) (PreH23 : (need_b <= 4)) (PreH24 : ((0 : Int) <= need_c)) (PreH25 : (need_c <= 4)) (PreH26 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  (BestBeforeMaskByBits a b c (fam + 1) best)

noncomputable def solver_entail_wit_6_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_a > a)) (PreH2 : (s > 7)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 10)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 10)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 10)) (PreH9 : ((0 : Int) <= fam)) (PreH10 : (fam < 128)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= 7)) (PreH13 : (BestBeforeMaskByBits a b c fam best)) (PreH14 : (1 <= s)) (PreH15 : (s <= 8)) (PreH16 : ((0 : Int) <= cnt)) (PreH17 : (cnt <= 7)) (PreH18 : ((0 : Int) <= need_a)) (PreH19 : (need_a <= 4)) (PreH20 : ((0 : Int) <= need_b)) (PreH21 : (need_b <= 4)) (PreH22 : ((0 : Int) <= need_c)) (PreH23 : (need_c <= 4)) (PreH24 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= (fam + 1)) ” &&
  “ ((fam + 1) <= 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_a > a)) (PreH2 : (s > 7)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 10)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 10)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 10)) (PreH9 : ((0 : Int) <= fam)) (PreH10 : (fam < 128)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= 7)) (PreH13 : (BestBeforeMaskByBits a b c fam best)) (PreH14 : (1 <= s)) (PreH15 : (s <= 8)) (PreH16 : ((0 : Int) <= cnt)) (PreH17 : (cnt <= 7)) (PreH18 : ((0 : Int) <= need_a)) (PreH19 : (need_a <= 4)) (PreH20 : ((0 : Int) <= need_b)) (PreH21 : (need_b <= 4)) (PreH22 : ((0 : Int) <= need_c)) (PreH23 : (need_c <= 4)) (PreH24 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_a > a)) (PreH2 : (s > 7)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 10)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 10)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 10)) (PreH9 : ((0 : Int) <= fam)) (PreH10 : (fam < 128)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= 7)) (PreH13 : (BestBeforeMaskByBits a b c fam best)) (PreH14 : (1 <= s)) (PreH15 : (s <= 8)) (PreH16 : ((0 : Int) <= cnt)) (PreH17 : (cnt <= 7)) (PreH18 : ((0 : Int) <= need_a)) (PreH19 : (need_a <= 4)) (PreH20 : ((0 : Int) <= need_b)) (PreH21 : (need_b <= 4)) (PreH22 : ((0 : Int) <= need_c)) (PreH23 : (need_c <= 4)) (PreH24 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  (BestBeforeMaskByBits a b c (fam + 1) best)

noncomputable def solver_entail_wit_6_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_b > b)) (PreH2 : (need_a <= a)) (PreH3 : (s > 7)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 10)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 10)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 10)) (PreH10 : ((0 : Int) <= fam)) (PreH11 : (fam < 128)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 7)) (PreH14 : (BestBeforeMaskByBits a b c fam best)) (PreH15 : (1 <= s)) (PreH16 : (s <= 8)) (PreH17 : ((0 : Int) <= cnt)) (PreH18 : (cnt <= 7)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= (fam + 1)) ” &&
  “ ((fam + 1) <= 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_b > b)) (PreH2 : (need_a <= a)) (PreH3 : (s > 7)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 10)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 10)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 10)) (PreH10 : ((0 : Int) <= fam)) (PreH11 : (fam < 128)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 7)) (PreH14 : (BestBeforeMaskByBits a b c fam best)) (PreH15 : (1 <= s)) (PreH16 : (s <= 8)) (PreH17 : ((0 : Int) <= cnt)) (PreH18 : (cnt <= 7)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_b > b)) (PreH2 : (need_a <= a)) (PreH3 : (s > 7)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 10)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 10)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 10)) (PreH10 : ((0 : Int) <= fam)) (PreH11 : (fam < 128)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 7)) (PreH14 : (BestBeforeMaskByBits a b c fam best)) (PreH15 : (1 <= s)) (PreH16 : (s <= 8)) (PreH17 : ((0 : Int) <= cnt)) (PreH18 : (cnt <= 7)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  (BestBeforeMaskByBits a b c (fam + 1) best)

noncomputable def solver_entail_wit_6_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (cnt <= best)) (PreH2 : (need_c <= c)) (PreH3 : (need_b <= b)) (PreH4 : (need_a <= a)) (PreH5 : (s > 7)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 10)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 10)) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= 10)) (PreH12 : ((0 : Int) <= fam)) (PreH13 : (fam < 128)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 7)) (PreH16 : (BestBeforeMaskByBits a b c fam best)) (PreH17 : (1 <= s)) (PreH18 : (s <= 8)) (PreH19 : ((0 : Int) <= cnt)) (PreH20 : (cnt <= 7)) (PreH21 : ((0 : Int) <= need_a)) (PreH22 : (need_a <= 4)) (PreH23 : ((0 : Int) <= need_b)) (PreH24 : (need_b <= 4)) (PreH25 : ((0 : Int) <= need_c)) (PreH26 : (need_c <= 4)) (PreH27 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= (fam + 1)) ” &&
  “ ((fam + 1) <= 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (cnt <= best)) (PreH2 : (need_c <= c)) (PreH3 : (need_b <= b)) (PreH4 : (need_a <= a)) (PreH5 : (s > 7)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 10)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 10)) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= 10)) (PreH12 : ((0 : Int) <= fam)) (PreH13 : (fam < 128)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 7)) (PreH16 : (BestBeforeMaskByBits a b c fam best)) (PreH17 : (1 <= s)) (PreH18 : (s <= 8)) (PreH19 : ((0 : Int) <= cnt)) (PreH20 : (cnt <= 7)) (PreH21 : ((0 : Int) <= need_a)) (PreH22 : (need_a <= 4)) (PreH23 : ((0 : Int) <= need_b)) (PreH24 : (need_b <= 4)) (PreH25 : ((0 : Int) <= need_c)) (PreH26 : (need_c <= 4)) (PreH27 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (cnt <= best)) (PreH2 : (need_c <= c)) (PreH3 : (need_b <= b)) (PreH4 : (need_a <= a)) (PreH5 : (s > 7)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 10)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 10)) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= 10)) (PreH12 : ((0 : Int) <= fam)) (PreH13 : (fam < 128)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 7)) (PreH16 : (BestBeforeMaskByBits a b c fam best)) (PreH17 : (1 <= s)) (PreH18 : (s <= 8)) (PreH19 : ((0 : Int) <= cnt)) (PreH20 : (cnt <= 7)) (PreH21 : ((0 : Int) <= need_a)) (PreH22 : (need_a <= 4)) (PreH23 : ((0 : Int) <= need_b)) (PreH24 : (need_b <= 4)) (PreH25 : ((0 : Int) <= need_c)) (PreH26 : (need_c <= 4)) (PreH27 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  (BestBeforeMaskByBits a b c (fam + 1) best)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : (fam >= 128)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam <= 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_lib.Spec  a b c best) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : (fam >= 128)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam <= 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_lib.Spec  a b c best) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : (fam >= 128)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam <= 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_lib.Spec  a b c best)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ (d < 3) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= s) ” &&
  “ (s <= 7) ” &&
  “ (1 <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d <= 3) ” &&
  “ ((0 : Int) <= need_a) ” &&
  “ (need_a <= 4) ” &&
  “ ((0 : Int) <= need_b) ” &&
  “ (need_b <= 4) ” &&
  “ ((0 : Int) <= need_c) ” &&
  “ (need_c <= 4) ” &&
  “ (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c) ” &&
  “ ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int)) ”
  &&  (((( &( "need" ) ) + (d * sizeof(INT)))) # Int |-> ((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int))))
  ** (intArray.missing_i ( &( "need" ) ) d (0 : Int) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ (d < 3) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= s) ” &&
  “ (s <= 7) ” &&
  “ (1 <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d <= 3) ” &&
  “ ((0 : Int) <= need_a) ” &&
  “ (need_a <= 4) ” &&
  “ ((0 : Int) <= need_b) ” &&
  “ (need_b <= 4) ” &&
  “ ((0 : Int) <= need_c) ” &&
  “ (need_c <= 4) ” &&
  “ (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c) ” &&
  “ ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int)) ”
  &&  (((( &( "need" ) ) + (d * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "need" ) ) d (0 : Int) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s > 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  (intArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ (s > 7) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= s) ” &&
  “ (s <= 8) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ ((0 : Int) <= need_a) ” &&
  “ (need_a <= 4) ” &&
  “ ((0 : Int) <= need_b) ” &&
  “ (need_b <= 4) ” &&
  “ ((0 : Int) <= need_c) ” &&
  “ (need_c <= 4) ” &&
  “ (FamilyPrefixByBits fam s cnt need_a need_b need_c) ”
  &&  (((( &( "need" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> (need_a))
  ** (intArray.missing_i ( &( "need" ) ) (0 : Int) (0 : Int) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_a <= a)) (PreH2 : (s > 7)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 10)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 10)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 10)) (PreH9 : ((0 : Int) <= fam)) (PreH10 : (fam < 128)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= 7)) (PreH13 : (BestBeforeMaskByBits a b c fam best)) (PreH14 : (1 <= s)) (PreH15 : (s <= 8)) (PreH16 : ((0 : Int) <= cnt)) (PreH17 : (cnt <= 7)) (PreH18 : ((0 : Int) <= need_a)) (PreH19 : (need_a <= 4)) (PreH20 : ((0 : Int) <= need_b)) (PreH21 : (need_b <= 4)) (PreH22 : ((0 : Int) <= need_c)) (PreH23 : (need_c <= 4)) (PreH24 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  (intArray.full ( &( "need" ) ) 3 ((@replace_Znth Int) ((0 : Int)) (need_a) ((need_a :: (need_b :: (need_c :: (@List.nil Int)))))))
|--
  “ (need_a <= a) ” &&
  “ (s > 7) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= s) ” &&
  “ (s <= 8) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ ((0 : Int) <= need_a) ” &&
  “ (need_a <= 4) ” &&
  “ ((0 : Int) <= need_b) ” &&
  “ (need_b <= 4) ” &&
  “ ((0 : Int) <= need_c) ” &&
  “ (need_c <= 4) ” &&
  “ (FamilyPrefixByBits fam s cnt need_a need_b need_c) ”
  &&  (((( &( "need" ) ) + (1 * sizeof(INT)))) # Int |-> (need_b))
  ** (intArray.missing_i ( &( "need" ) ) 1 (0 : Int) 3 ((@replace_Znth Int) ((0 : Int)) (need_a) ((need_a :: (need_b :: (need_c :: (@List.nil Int)))))))

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_b <= b)) (PreH2 : (need_a <= a)) (PreH3 : (s > 7)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 10)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 10)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 10)) (PreH10 : ((0 : Int) <= fam)) (PreH11 : (fam < 128)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 7)) (PreH14 : (BestBeforeMaskByBits a b c fam best)) (PreH15 : (1 <= s)) (PreH16 : (s <= 8)) (PreH17 : ((0 : Int) <= cnt)) (PreH18 : (cnt <= 7)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  (intArray.full ( &( "need" ) ) 3 ((@replace_Znth Int) (1) (need_b) (((@replace_Znth Int) ((0 : Int)) (need_a) ((need_a :: (need_b :: (need_c :: (@List.nil Int)))))))))
|--
  “ (need_b <= b) ” &&
  “ (need_a <= a) ” &&
  “ (s > 7) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= s) ” &&
  “ (s <= 8) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ ((0 : Int) <= need_a) ” &&
  “ (need_a <= 4) ” &&
  “ ((0 : Int) <= need_b) ” &&
  “ (need_b <= 4) ” &&
  “ ((0 : Int) <= need_c) ” &&
  “ (need_c <= 4) ” &&
  “ (FamilyPrefixByBits fam s cnt need_a need_b need_c) ”
  &&  (((( &( "need" ) ) + (2 * sizeof(INT)))) # Int |-> (need_c))
  ** (intArray.missing_i ( &( "need" ) ) 2 (0 : Int) 3 ((@replace_Znth Int) (1) (need_b) (((@replace_Znth Int) ((0 : Int)) (need_a) ((need_a :: (need_b :: (need_c :: (@List.nil Int)))))))))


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
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_3 : solver_entail_wit_6_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_4 : solver_entail_wit_6_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_5 : solver_entail_wit_6_5 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal
