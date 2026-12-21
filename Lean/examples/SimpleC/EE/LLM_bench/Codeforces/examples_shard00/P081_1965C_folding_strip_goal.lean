import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P081_1965C_folding_strip_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((( &( "mx" ) )) # Int |->_)
  ** ((( &( "mn" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "cur" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((( &( "mn" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "mx" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "mn" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "cur" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((-i) <= mn)) (PreH9 : (mn <= cur)) (PreH10 : (cur <= mx)) (PreH11 : (mx <= i)) (PreH12 : ((Z.land cur 1) = (Z.land i 1))) (PreH13 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((-i) <= mn)) (PreH9 : (mn <= cur)) (PreH10 : (cur <= mx)) (PreH11 : (mx <= i)) (PreH12 : ((Z.land cur 1) = (Z.land i 1))) (PreH13 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((Z.land cur 1) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((-i) <= mn)) (PreH10 : (mn <= cur)) (PreH11 : (cur <= mx)) (PreH12 : (mx <= i)) (PreH13 : ((Z.land cur 1) = (Z.land i 1))) (PreH14 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((Z.land cur 1) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((-i) <= mn)) (PreH10 : (mn <= cur)) (PreH11 : (cur <= mx)) (PreH12 : (mx <= i)) (PreH13 : ((Z.land cur 1) = (Z.land i 1))) (PreH14 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Z.land cur 1) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= ((@Zlength Int) (text)))) (PreH5 : (((@Zlength Int) (text)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((-i) <= mn)) (PreH11 : (mn <= cur)) (PreH12 : (cur <= mx)) (PreH13 : (mx <= i)) (PreH14 : ((Z.land cur 1) = (Z.land i 1))) (PreH15 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ ((cur + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cur + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Z.land cur 1) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= ((@Zlength Int) (text)))) (PreH5 : (((@Zlength Int) (text)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((-i) <= mn)) (PreH11 : (mn <= cur)) (PreH12 : (cur <= mx)) (PreH13 : (mx <= i)) (PreH14 : ((Z.land cur 1) = (Z.land i 1))) (PreH15 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((Z.land cur 1) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= ((@Zlength Int) (text)))) (PreH5 : (((@Zlength Int) (text)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((-i) <= mn)) (PreH11 : (mn <= cur)) (PreH12 : (cur <= mx)) (PreH13 : (mx <= i)) (PreH14 : ((Z.land cur 1) = (Z.land i 1))) (PreH15 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ ((cur + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cur + 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((Z.land cur 1) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= ((@Zlength Int) (text)))) (PreH5 : (((@Zlength Int) (text)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((-i) <= mn)) (PreH11 : (mn <= cur)) (PreH12 : (cur <= mx)) (PreH13 : (mx <= i)) (PreH14 : ((Z.land cur 1) = (Z.land i 1))) (PreH15 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((Z.land cur 1) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= ((@Zlength Int) (text)))) (PreH5 : (((@Zlength Int) (text)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((-i) <= mn)) (PreH11 : (mn <= cur)) (PreH12 : (cur <= mx)) (PreH13 : (mx <= i)) (PreH14 : ((Z.land cur 1) = (Z.land i 1))) (PreH15 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ ((cur - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cur - 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((Z.land cur 1) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= ((@Zlength Int) (text)))) (PreH5 : (((@Zlength Int) (text)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((-i) <= mn)) (PreH11 : (mn <= cur)) (PreH12 : (cur <= mx)) (PreH13 : (mx <= i)) (PreH14 : ((Z.land cur 1) = (Z.land i 1))) (PreH15 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Z.land cur 1) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= ((@Zlength Int) (text)))) (PreH5 : (((@Zlength Int) (text)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((-i) <= mn)) (PreH11 : (mn <= cur)) (PreH12 : (cur <= mx)) (PreH13 : (mx <= i)) (PreH14 : ((Z.land cur 1) = (Z.land i 1))) (PreH15 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ ((cur - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cur - 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Z.land cur 1) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= ((@Zlength Int) (text)))) (PreH5 : (((@Zlength Int) (text)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((-i) <= mn)) (PreH11 : (mn <= cur)) (PreH12 : (cur <= mx)) (PreH13 : (mx <= i)) (PreH14 : ((Z.land cur 1) = (Z.land i 1))) (PreH15 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) < mn)) (PreH2 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : ((Z.land cur 1) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (1 <= ((@Zlength Int) (text)))) (PreH6 : (((@Zlength Int) (text)) <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((-i) <= mn)) (PreH12 : (mn <= cur)) (PreH13 : (cur <= mx)) (PreH14 : (mx <= i)) (PreH15 : ((Z.land cur 1) = (Z.land i 1))) (PreH16 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur + 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ False ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) < mn)) (PreH2 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH3 : ((Z.land cur 1) = (0 : Int))) (PreH4 : (i < n)) (PreH5 : (1 <= ((@Zlength Int) (text)))) (PreH6 : (((@Zlength Int) (text)) <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((-i) <= mn)) (PreH12 : (mn <= cur)) (PreH13 : (cur <= mx)) (PreH14 : (mx <= i)) (PreH15 : ((Z.land cur 1) = (Z.land i 1))) (PreH16 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur + 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ False ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) > mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "cur" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ False ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) > mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "cur" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ False ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) > mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ False ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) > mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ False ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur + 1)))
  ** ((( &( "mx" ) )) # Int |-> ((cur + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur + 1)))
  ** ((( &( "mx" ) )) # Int |-> ((cur + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur + 1)))
  ** ((( &( "mx" ) )) # Int |-> ((cur + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur + 1)))
  ** ((( &( "mx" ) )) # Int |-> ((cur + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "cur" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "cur" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "cur" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "cur" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur + 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur + 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur + 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur + 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> ((cur - 1)))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((-i) <= mn)) (PreH9 : (mn <= cur)) (PreH10 : (cur <= mx)) (PreH11 : (mx <= i)) (PreH12 : ((Z.land cur 1) = (Z.land i 1))) (PreH13 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((mx - mn) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (mx - mn)) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (n : Int) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((-(0 : Int)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((Z.land (0 : Int) 1) = (Z.land (0 : Int) 1)) ” &&
  “ (FoldPrefixAlternatingState text (0 : Int) (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (0 : Int) (0 : Int) (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  (FoldPrefixAlternatingState text (0 : Int) (0 : Int) (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= mn) ” &&
  “ (mn <= (cur + 1)) ” &&
  “ ((cur + 1) <= (cur + 1)) ” &&
  “ ((cur + 1) <= (i + 1)) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn (cur + 1)) ”
  &&  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn (cur + 1)) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn (cur + 1))

noncomputable def solver_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1))

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= mn) ” &&
  “ (mn <= (cur + 1)) ” &&
  “ ((cur + 1) <= (cur + 1)) ” &&
  “ ((cur + 1) <= (i + 1)) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn (cur + 1)) ”
  &&  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn (cur + 1)) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn (cur + 1))

noncomputable def solver_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1))

noncomputable def solver_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= (cur - 1)) ” &&
  “ ((cur - 1) <= (cur - 1)) ” &&
  “ ((cur - 1) <= mx) ” &&
  “ (mx <= (i + 1)) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) (cur - 1) mx) ”
  &&  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) (cur - 1) mx) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (FoldPrefixAlternatingState text (i + 1) (cur - 1) (cur - 1) mx)

noncomputable def solver_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1))

noncomputable def solver_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= (cur - 1)) ” &&
  “ ((cur - 1) <= (cur - 1)) ” &&
  “ ((cur - 1) <= mx) ” &&
  “ (mx <= (i + 1)) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) (cur - 1) mx) ”
  &&  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) (cur - 1) mx) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (FoldPrefixAlternatingState text (i + 1) (cur - 1) (cur - 1) mx)

noncomputable def solver_entail_wit_2_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1))

noncomputable def solver_entail_wit_2_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= mn) ” &&
  “ (mn <= (cur + 1)) ” &&
  “ ((cur + 1) <= mx) ” &&
  “ (mx <= (i + 1)) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn mx) ”
  &&  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn mx) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn mx)

noncomputable def solver_entail_wit_2_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1))

noncomputable def solver_entail_wit_2_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= mn) ” &&
  “ (mn <= (cur + 1)) ” &&
  “ ((cur + 1) <= mx) ” &&
  “ (mx <= (i + 1)) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn mx) ”
  &&  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn mx) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn mx)

noncomputable def solver_entail_wit_2_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1))

noncomputable def solver_entail_wit_2_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= mn) ” &&
  “ (mn <= (cur - 1)) ” &&
  “ ((cur - 1) <= mx) ” &&
  “ (mx <= (i + 1)) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) mn mx) ”
  &&  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) mn mx) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (FoldPrefixAlternatingState text (i + 1) (cur - 1) mn mx)

noncomputable def solver_entail_wit_2_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1))

noncomputable def solver_entail_wit_2_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= mn) ” &&
  “ (mn <= (cur - 1)) ” &&
  “ ((cur - 1) <= mx) ” &&
  “ (mx <= (i + 1)) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) mn mx) ”
  &&  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) mn mx) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (FoldPrefixAlternatingState text (i + 1) (cur - 1) mn mx)

noncomputable def solver_entail_wit_2_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((-i) <= mn)) (PreH9 : (mn <= cur)) (PreH10 : (cur <= mx)) (PreH11 : (mx <= i)) (PreH12 : ((Z.land cur 1) = (Z.land i 1))) (PreH13 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (SpecAlternatingEdges text (mx - mn)) ”
  &&  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((-i) <= mn)) (PreH9 : (mn <= cur)) (PreH10 : (cur <= mx)) (PreH11 : (mx <= i)) (PreH12 : ((Z.land cur 1) = (Z.land i 1))) (PreH13 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (SpecAlternatingEdges text (mx - mn)) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((-i) <= mn)) (PreH9 : (mn <= cur)) (PreH10 : (cur <= mx)) (PreH11 : (mx <= i)) (PreH12 : ((Z.land cur 1) = (Z.land i 1))) (PreH13 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (SpecAlternatingEdges text (mx - mn))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((Z.land cur 1) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((-i) <= mn)) (PreH10 : (mn <= cur)) (PreH11 : (cur <= mx)) (PreH12 : (mx <= i)) (PreH13 : ((Z.land cur 1) = (Z.land i 1))) (PreH14 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((Z.land cur 1) ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((-i) <= mn) ” &&
  “ (mn <= cur) ” &&
  “ (cur <= mx) ” &&
  “ (mx <= i) ” &&
  “ ((Z.land cur 1) = (Z.land i 1)) ” &&
  “ (FoldPrefixAlternatingState text i cur mn mx) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((Z.land cur 1) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((-i) <= mn)) (PreH10 : (mn <= cur)) (PreH11 : (cur <= mx)) (PreH12 : (mx <= i)) (PreH13 : ((Z.land cur 1) = (Z.land i 1))) (PreH14 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((Z.land cur 1) = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((-i) <= mn) ” &&
  “ (mn <= cur) ” &&
  “ (cur <= mx) ” &&
  “ (mx <= i) ” &&
  “ ((Z.land cur 1) = (Z.land i 1)) ” &&
  “ (FoldPrefixAlternatingState text i cur mn mx) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))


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
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
  proof_of_solver_safety_wit_35 : solver_safety_wit_35 (programVariables := programVariables)
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
  proof_of_solver_safety_wit_37 : solver_safety_wit_37 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_4 : solver_entail_wit_2_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_5 : solver_entail_wit_2_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_6 : solver_entail_wit_2_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_7 : solver_entail_wit_2_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_8 : solver_entail_wit_2_8 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_goal
