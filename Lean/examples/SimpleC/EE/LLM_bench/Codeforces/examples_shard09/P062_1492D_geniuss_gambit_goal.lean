import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.stddef_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.stddef_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P062_1492D_geniuss_gambit_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (1 <= b)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= (a + b))) (PreH5 : ((a + b) <= 200000)) ,
  ((( &( "n" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (charArray.undef_full x ((a + b) + 1))
  ** (charArray.undef_full y ((a + b) + 1))
|--
  “ ((a + b) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (a + b)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (1 <= b)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= (a + b))) (PreH5 : ((a + b) <= 200000)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> ((a + b)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (charArray.undef_full x ((a + b) + 1))
  ** (charArray.undef_full y ((a + b) + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= b)) ,
  (charArray.full x (i + 1) (((@repeat_Z Int) (49) (i)) ++ (49 :: (@List.nil Int))))
  ** (charArray.undef_seg x (i + 1) (n + 1))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_full y (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= b)) ,
  (charArray.full x (i + 1) (((@repeat_Z Int) (49) (i)) ++ (49 :: (@List.nil Int))))
  ** (charArray.undef_seg x (i + 1) (n + 1))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_full y (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= b)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full x i ((@repeat_Z Int) (49) (i)))
  ** (charArray.undef_seg x i (n + 1))
  ** (charArray.undef_full y (n + 1))
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)) ,
  (charArray.full x (i + 1) ((((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))) ++ (48 :: (@List.nil Int))))
  ** (charArray.undef_seg x (i + 1) (n + 1))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_full y (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)) ,
  (charArray.full x (i + 1) ((((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))) ++ (48 :: (@List.nil Int))))
  ** (charArray.undef_seg x (i + 1) (n + 1))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_full y (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full x i (((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))))
  ** (charArray.undef_seg x i (n + 1))
  ** (charArray.undef_full y (n + 1))
|--
  “ (48 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 48) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full x i (((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))))
  ** (charArray.undef_seg x i (n + 1))
  ** (charArray.undef_full y (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (1 <= b)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : ((n + 1) < INT_MAX)) (PreH9 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH10 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.undef_full y (n + 1))
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (1 <= b)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : ((n + 1) < INT_MAX)) (PreH9 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH10 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.undef_full y (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (1 <= b)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : ((n + 1) < INT_MAX)) (PreH9 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH10 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : (k = (0 : Int))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (CanonicalGambit a b k)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (k ≠ (0 : Int))) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : ((n + 1) < INT_MAX)) (PreH10 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH11 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (k ≠ (0 : Int))) (PreH3 : (n = (a + b))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (1 <= b)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : ((n + 1) < INT_MAX)) (PreH11 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH12 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (b >= 2)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (k ≠ (0 : Int))) (PreH4 : (n = (a + b))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (1 <= b)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (n <= 200000)) (PreH10 : ((0 : Int) <= n)) (PreH11 : ((n + 1) < INT_MAX)) (PreH12 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH13 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((n - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 2)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (b >= 2)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (k ≠ (0 : Int))) (PreH4 : (n = (a + b))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (1 <= b)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (n <= 200000)) (PreH10 : ((0 : Int) <= n)) (PreH11 : ((n + 1) < INT_MAX)) (PreH12 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH13 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (k > (n - 2))) (PreH9 : (GambitImpossible a b k)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b < 2)) (PreH9 : (GambitImpossible a b k)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (a = (0 : Int))) (PreH9 : (GambitImpossible a b k)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (k <= a)) (PreH2 : (k <= (n - 2))) (PreH3 : (b >= 2)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n = (a + b))) (PreH7 : ((0 : Int) <= a)) (PreH8 : (1 <= b)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((n + 1) < INT_MAX)) (PreH14 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH15 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((b - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (b - 1)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (k <= a)) (PreH2 : (k <= (n - 2))) (PreH3 : (b >= 2)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n = (a + b))) (PreH7 : ((0 : Int) <= a)) (PreH8 : (1 <= b)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((n + 1) < INT_MAX)) (PreH14 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH15 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (k <= a)) (PreH2 : (k <= (n - 2))) (PreH3 : (b >= 2)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n = (a + b))) (PreH7 : ((0 : Int) <= a)) (PreH8 : (1 <= b)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((n + 1) < INT_MAX)) (PreH14 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH15 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> ((b - 1)))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (((b - 1) + k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((b - 1) + k)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (k > a)) (PreH2 : (k <= (n - 2))) (PreH3 : (b >= 2)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n = (a + b))) (PreH7 : ((0 : Int) <= a)) (PreH8 : (1 <= b)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((n + 1) < INT_MAX)) (PreH14 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH15 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (k > a)) (PreH2 : (k <= (n - 2))) (PreH3 : (b >= 2)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n = (a + b))) (PreH7 : ((0 : Int) <= a)) (PreH8 : (1 <= b)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((n + 1) < INT_MAX)) (PreH14 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH15 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (k > a)) (PreH2 : (k <= (n - 2))) (PreH3 : (b >= 2)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n = (a + b))) (PreH7 : ((0 : Int) <= a)) (PreH8 : (1 <= b)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((n + 1) < INT_MAX)) (PreH14 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH15 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  ((( &( "j" ) )) # Int |-> ((n - 1)))
  ** ((( &( "i" ) )) # Int |->_)
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (((n - 1) - k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((n - 1) - k)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (1 <= (b - 1))) (PreH2 : ((b - 1) < ((b - 1) + k))) (PreH3 : (((b - 1) + k) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k <= a)) (PreH11 : (k <= (n - 2))) (PreH12 : (b >= 2)) (PreH13 : (a ≠ (0 : Int))) (PreH14 : (k ≠ (0 : Int))) (PreH15 : (n = (a + b))) (PreH16 : ((0 : Int) <= a)) (PreH17 : (1 <= b)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : ((0 : Int) <= n)) (PreH22 : ((n + 1) < INT_MAX)) (PreH23 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH24 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  ((( &( "i" ) )) # Int |-> ((b - 1)))
  ** ((( &( "j" ) )) # Int |-> (((b - 1) + k)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (48 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 48) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (1 <= ((n - 1) - k))) (PreH2 : (((n - 1) - k) < (n - 1))) (PreH3 : ((n - 1) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k > a)) (PreH11 : (k <= (n - 2))) (PreH12 : (b >= 2)) (PreH13 : (a ≠ (0 : Int))) (PreH14 : (k ≠ (0 : Int))) (PreH15 : (n = (a + b))) (PreH16 : ((0 : Int) <= a)) (PreH17 : (1 <= b)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : ((0 : Int) <= n)) (PreH22 : ((n + 1) < INT_MAX)) (PreH23 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH24 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  ((( &( "i" ) )) # Int |-> (((n - 1) - k)))
  ** ((( &( "j" ) )) # Int |-> ((n - 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (48 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 48) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (1 <= (b - 1))) (PreH2 : ((b - 1) < ((b - 1) + k))) (PreH3 : (((b - 1) + k) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k <= a)) (PreH11 : (k <= (n - 2))) (PreH12 : (b >= 2)) (PreH13 : (a ≠ (0 : Int))) (PreH14 : (k ≠ (0 : Int))) (PreH15 : (n = (a + b))) (PreH16 : ((0 : Int) <= a)) (PreH17 : (1 <= b)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : ((0 : Int) <= n)) (PreH22 : ((n + 1) < INT_MAX)) (PreH23 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH24 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) ((@replace_Znth Int) ((b - 1)) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))
  ** ((( &( "i" ) )) # Int |-> ((b - 1)))
  ** ((( &( "j" ) )) # Int |-> (((b - 1) + k)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (1 <= ((n - 1) - k))) (PreH2 : (((n - 1) - k) < (n - 1))) (PreH3 : ((n - 1) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k > a)) (PreH11 : (k <= (n - 2))) (PreH12 : (b >= 2)) (PreH13 : (a ≠ (0 : Int))) (PreH14 : (k ≠ (0 : Int))) (PreH15 : (n = (a + b))) (PreH16 : ((0 : Int) <= a)) (PreH17 : (1 <= b)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : ((0 : Int) <= n)) (PreH22 : ((n + 1) < INT_MAX)) (PreH23 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH24 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) ((@replace_Znth Int) (((n - 1) - k)) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))
  ** ((( &( "i" ) )) # Int |-> (((n - 1) - k)))
  ** ((( &( "j" ) )) # Int |-> ((n - 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (1 <= b)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((0 : Int) < k)) (PreH8 : ((0 : Int) < a)) (PreH9 : (2 <= b)) (PreH10 : (k <= (n - 2))) (PreH11 : (1 <= i)) (PreH12 : (i < j)) (PreH13 : (j < n)) (PreH14 : ((j - i) = k)) (PreH15 : (k > a)) (PreH16 : (j = (n - 1))) (PreH17 : (i = (j - k))) (PreH18 : (CanonicalGambit a b k)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) ((@replace_Znth Int) (j) (49) (((@replace_Znth Int) (i) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (1 <= b)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((0 : Int) < k)) (PreH8 : ((0 : Int) < a)) (PreH9 : (2 <= b)) (PreH10 : (k <= (n - 2))) (PreH11 : (1 <= i)) (PreH12 : (i < j)) (PreH13 : (j < n)) (PreH14 : ((j - i) = k)) (PreH15 : (k <= a)) (PreH16 : (i = (b - 1))) (PreH17 : (j = (i + k))) (PreH18 : (CanonicalGambit a b k)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) ((@replace_Znth Int) (j) (49) (((@replace_Znth Int) (i) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (1 <= b)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= (a + b))) (PreH5 : ((a + b) <= 200000)) ,
  (charArray.undef_full x ((a + b) + 1))
  ** (charArray.undef_full y ((a + b) + 1))
|--
  “ ((a + b) = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= (a + b)) ” &&
  “ ((a + b) <= 200000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= b) ”
  &&  (charArray.full x (0 : Int) ((@repeat_Z Int) (49) ((0 : Int))))
  ** (charArray.undef_seg x (0 : Int) ((a + b) + 1))
  ** (charArray.undef_full y ((a + b) + 1))
) ∨
(
forall (a : Int) (b : Int) (k : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (1 <= b)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= (a + b))) (PreH5 : ((a + b) <= 200000)) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) (49) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (1 <= b)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= (a + b))) (PreH5 : ((a + b) <= 200000)) ,
  (((@repeat_Z Int) (49) ((0 : Int))) = (@List.nil Int))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= b)) ,
  (charArray.full x (i + 1) (((@repeat_Z Int) (49) (i)) ++ (49 :: (@List.nil Int))))
  ** (charArray.undef_seg x (i + 1) (n + 1))
  ** (charArray.undef_full y (n + 1))
|--
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= b) ”
  &&  (charArray.full x (i + 1) ((@repeat_Z Int) (49) ((i + 1))))
  ** (charArray.undef_seg x (i + 1) (n + 1))
  ** (charArray.undef_full y (n + 1))
) ∨
(
forall (a : Int) (b : Int) (k : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= b)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) (49) (i)) ++ (49 :: (@List.nil Int))) = ((@repeat_Z Int) (49) ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= b)) ,
  ((((@repeat_Z Int) (49) (i)) ++ (49 :: (@List.nil Int))) = ((@repeat_Z Int) (49) ((i + 1))))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= b)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= b)) ,
  (charArray.full x i ((@repeat_Z Int) (49) (i)))
  ** (charArray.undef_seg x i (n + 1))
  ** (charArray.undef_full y (n + 1))
|--
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ (b <= b) ” &&
  “ (b <= n) ”
  &&  (charArray.full x b (((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((b - b)))))
  ** (charArray.undef_seg x b (n + 1))
  ** (charArray.undef_full y (n + 1))
) ∨
(
forall (a : Int) (b : Int) (k : Int) (x : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= b)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= b)) ,
  (charArray.full x i ((@repeat_Z Int) (49) (i)))
|--
  (charArray.full x b (((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((b - b)))))
)

noncomputable def solver_entail_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= b)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= b)) ,
  (charArray.full x i ((@repeat_Z Int) (49) (i)))
|--
  (charArray.full x b (((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((b - b)))))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)) ,
  (charArray.full x (i + 1) ((((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))) ++ (48 :: (@List.nil Int))))
  ** (charArray.undef_seg x (i + 1) (n + 1))
  ** (charArray.undef_full y (n + 1))
|--
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ (b <= (i + 1)) ” &&
  “ ((i + 1) <= n) ”
  &&  (charArray.full x (i + 1) (((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) (((i + 1) - b)))))
  ** (charArray.undef_seg x (i + 1) (n + 1))
  ** (charArray.undef_full y (n + 1))
) ∨
(
forall (a : Int) (b : Int) (k : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)) ,
  TT && emp 
|--
  “ (((((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))) ++ (48 :: (@List.nil Int))) = (((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) (((i + 1) - b))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)) ,
  (((((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))) ++ (48 :: (@List.nil Int))) = (((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) (((i + 1) - b)))))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)) ,
  (charArray.full x (i + 1) ((((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))) ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg x (i + 1) (n + 1))
  ** (charArray.undef_full y (n + 1))
|--
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((n + 1) < INT_MAX) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))) ” &&
  “ (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1)) ”
  &&  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.undef_full y (n + 1))
) ∨
(
forall (a : Int) (b : Int) (k : Int) (x : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)) ,
  (charArray.full x (i + 1) ((((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))) ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = ((a + b) + 1)) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))) ”
  &&  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)) ,
  (charArray.full x (i + 1) ((((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))) ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = ((a + b) + 1)) ”

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)) ,
  (charArray.full x (i + 1) ((((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))) ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))) ”

noncomputable def solver_entail_wit_5_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)) ,
  (charArray.full x (i + 1) ((((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))) ++ ((0 : Int) :: (@List.nil Int))))
|--
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : ((n + 1) < INT_MAX)) (PreH10 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH11 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ (n = (a + b)) ” &&
  “ (k = (0 : Int)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ (CanonicalGambit a b k) ”
  &&  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
) ∨
(
forall (a : Int) (b : Int) (k : Int) (n : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : ((n + 1) < INT_MAX)) (PreH10 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH11 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  TT && emp 
|--
  “ (CanonicalGambit a b (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (n : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : ((n + 1) < INT_MAX)) (PreH10 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH11 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (CanonicalGambit a b (0 : Int))

noncomputable def solver_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (b < 2)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (k ≠ (0 : Int))) (PreH4 : (n = (a + b))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (1 <= b)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (n <= 200000)) (PreH10 : ((0 : Int) <= n)) (PreH11 : ((n + 1) < INT_MAX)) (PreH12 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH13 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  (“ (n = (a + b)) ” &&
  “ ((0 : Int) < k) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ (k > (n - 2)) ” &&
  “ (GambitImpossible a b k) ”
  &&  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))))
  ||
  (“ (n = (a + b)) ” &&
  “ ((0 : Int) < k) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ (b < 2) ” &&
  “ (GambitImpossible a b k) ”
  &&  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))))

noncomputable def solver_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (a = (0 : Int))) (PreH2 : (k ≠ (0 : Int))) (PreH3 : (n = (a + b))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (1 <= b)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : ((n + 1) < INT_MAX)) (PreH11 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH12 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  (“ (n = (a + b)) ” &&
  “ ((0 : Int) < k) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ (k > (n - 2)) ” &&
  “ (GambitImpossible a b k) ”
  &&  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))))
  ||
  (“ (n = (a + b)) ” &&
  “ ((0 : Int) < k) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ (b < 2) ” &&
  “ (GambitImpossible a b k) ”
  &&  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))))
  ||
  (“ (n = (a + b)) ” &&
  “ ((0 : Int) < k) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ (a = (0 : Int)) ” &&
  “ (GambitImpossible a b k) ”
  &&  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))))

noncomputable def solver_entail_wit_7_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (k > (n - 2))) (PreH2 : (b >= 2)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (k ≠ (0 : Int))) (PreH5 : (n = (a + b))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (1 <= b)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : ((n + 1) < INT_MAX)) (PreH13 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH14 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ (n = (a + b)) ” &&
  “ ((0 : Int) < k) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ (k > (n - 2)) ” &&
  “ (GambitImpossible a b k) ”
  &&  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
) ∨
(
forall (a : Int) (b : Int) (k : Int) (n : Int) ,
forall (PreH1 : (k > (n - 2))) (PreH2 : (b >= 2)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (k ≠ (0 : Int))) (PreH5 : (n = (a + b))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (1 <= b)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : ((n + 1) < INT_MAX)) (PreH13 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH14 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  TT && emp 
|--
  “ (GambitImpossible a b k) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (n : Int) ,
forall (PreH1 : (k > (n - 2))) (PreH2 : (b >= 2)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (k ≠ (0 : Int))) (PreH5 : (n = (a + b))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (1 <= b)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : ((n + 1) < INT_MAX)) (PreH13 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH14 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (GambitImpossible a b k)

noncomputable def solver_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (k <= a)) (PreH2 : (k <= (n - 2))) (PreH3 : (b >= 2)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n = (a + b))) (PreH7 : ((0 : Int) <= a)) (PreH8 : (1 <= b)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((n + 1) < INT_MAX)) (PreH14 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH15 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  ((( &( "j" ) )) # Int |-> (((b - 1) + k)))
  ** ((( &( "i" ) )) # Int |-> ((b - 1)))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= (b - 1)) ” &&
  “ ((b - 1) < ((b - 1) + k)) ” &&
  “ (((b - 1) + k) < n) ” &&
  “ (k <= INT_MAX) ” &&
  “ (b <= INT_MAX) ” &&
  “ (a <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (b >= INT_MIN) ” &&
  “ (a >= INT_MIN) ” &&
  “ (k <= a) ” &&
  “ (k <= (n - 2)) ” &&
  “ (b >= 2) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (k ≠ (0 : Int)) ” &&
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((n + 1) < INT_MAX) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))) ” &&
  “ (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1)) ”
  &&  ((( &( "i" ) )) # Int |-> ((b - 1)))
  ** ((( &( "j" ) )) # Int |-> (((b - 1) + k)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))

noncomputable def solver_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (k > a)) (PreH2 : (k <= (n - 2))) (PreH3 : (b >= 2)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n = (a + b))) (PreH7 : ((0 : Int) <= a)) (PreH8 : (1 <= b)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((n + 1) < INT_MAX)) (PreH14 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH15 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  ((( &( "j" ) )) # Int |-> ((n - 1)))
  ** ((( &( "i" ) )) # Int |-> (((n - 1) - k)))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= ((n - 1) - k)) ” &&
  “ (((n - 1) - k) < (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (k <= INT_MAX) ” &&
  “ (b <= INT_MAX) ” &&
  “ (a <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (b >= INT_MIN) ” &&
  “ (a >= INT_MIN) ” &&
  “ (k > a) ” &&
  “ (k <= (n - 2)) ” &&
  “ (b >= 2) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (k ≠ (0 : Int)) ” &&
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((n + 1) < INT_MAX) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))) ” &&
  “ (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1)) ”
  &&  ((( &( "i" ) )) # Int |-> (((n - 1) - k)))
  ** ((( &( "j" ) )) # Int |-> ((n - 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))

noncomputable def solver_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (1 <= (b - 1))) (PreH2 : ((b - 1) < ((b - 1) + k))) (PreH3 : (((b - 1) + k) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k <= a)) (PreH11 : (k <= (n - 2))) (PreH12 : (b >= 2)) (PreH13 : (a ≠ (0 : Int))) (PreH14 : (k ≠ (0 : Int))) (PreH15 : (n = (a + b))) (PreH16 : ((0 : Int) <= a)) (PreH17 : (1 <= b)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : ((0 : Int) <= n)) (PreH22 : ((n + 1) < INT_MAX)) (PreH23 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH24 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) ((@replace_Znth Int) (((b - 1) + k)) (49) (((@replace_Znth Int) ((b - 1)) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) < k) ” &&
  “ ((0 : Int) < a) ” &&
  “ (2 <= b) ” &&
  “ (k <= (n - 2)) ” &&
  “ (1 <= (b - 1)) ” &&
  “ ((b - 1) < ((b - 1) + k)) ” &&
  “ (((b - 1) + k) < n) ” &&
  “ ((((b - 1) + k) - (b - 1)) = k) ” &&
  “ (k <= a) ” &&
  “ ((b - 1) = (b - 1)) ” &&
  “ (((b - 1) + k) = ((b - 1) + k)) ” &&
  “ (CanonicalGambit a b k) ”
  &&  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) ((@replace_Znth Int) (((b - 1) + k)) (49) (((@replace_Znth Int) ((b - 1)) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))))
) ∨
(
forall (a : Int) (b : Int) (k : Int) (n : Int) ,
forall (PreH1 : (1 <= (b - 1))) (PreH2 : ((b - 1) < ((b - 1) + k))) (PreH3 : (((b - 1) + k) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k <= a)) (PreH11 : (k <= (n - 2))) (PreH12 : (b >= 2)) (PreH13 : (a ≠ (0 : Int))) (PreH14 : (k ≠ (0 : Int))) (PreH15 : (n = (a + b))) (PreH16 : ((0 : Int) <= a)) (PreH17 : (1 <= b)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : ((0 : Int) <= n)) (PreH22 : ((n + 1) < INT_MAX)) (PreH23 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH24 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  TT && emp 
|--
  “ (CanonicalGambit a b k) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (n : Int) ,
forall (PreH1 : (1 <= (b - 1))) (PreH2 : ((b - 1) < ((b - 1) + k))) (PreH3 : (((b - 1) + k) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k <= a)) (PreH11 : (k <= (n - 2))) (PreH12 : (b >= 2)) (PreH13 : (a ≠ (0 : Int))) (PreH14 : (k ≠ (0 : Int))) (PreH15 : (n = (a + b))) (PreH16 : ((0 : Int) <= a)) (PreH17 : (1 <= b)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : ((0 : Int) <= n)) (PreH22 : ((n + 1) < INT_MAX)) (PreH23 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH24 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (CanonicalGambit a b k)

noncomputable def solver_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (1 <= ((n - 1) - k))) (PreH2 : (((n - 1) - k) < (n - 1))) (PreH3 : ((n - 1) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k > a)) (PreH11 : (k <= (n - 2))) (PreH12 : (b >= 2)) (PreH13 : (a ≠ (0 : Int))) (PreH14 : (k ≠ (0 : Int))) (PreH15 : (n = (a + b))) (PreH16 : ((0 : Int) <= a)) (PreH17 : (1 <= b)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : ((0 : Int) <= n)) (PreH22 : ((n + 1) < INT_MAX)) (PreH23 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH24 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) ((@replace_Znth Int) ((n - 1)) (49) (((@replace_Znth Int) (((n - 1) - k)) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) < k) ” &&
  “ ((0 : Int) < a) ” &&
  “ (2 <= b) ” &&
  “ (k <= (n - 2)) ” &&
  “ (1 <= ((n - 1) - k)) ” &&
  “ (((n - 1) - k) < (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (((n - 1) - ((n - 1) - k)) = k) ” &&
  “ (k > a) ” &&
  “ ((n - 1) = (n - 1)) ” &&
  “ (((n - 1) - k) = ((n - 1) - k)) ” &&
  “ (CanonicalGambit a b k) ”
  &&  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) ((@replace_Znth Int) ((n - 1)) (49) (((@replace_Znth Int) (((n - 1) - k)) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))))
) ∨
(
forall (a : Int) (b : Int) (k : Int) (n : Int) ,
forall (PreH1 : (1 <= ((n - 1) - k))) (PreH2 : (((n - 1) - k) < (n - 1))) (PreH3 : ((n - 1) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k > a)) (PreH11 : (k <= (n - 2))) (PreH12 : (b >= 2)) (PreH13 : (a ≠ (0 : Int))) (PreH14 : (k ≠ (0 : Int))) (PreH15 : (n = (a + b))) (PreH16 : ((0 : Int) <= a)) (PreH17 : (1 <= b)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : ((0 : Int) <= n)) (PreH22 : ((n + 1) < INT_MAX)) (PreH23 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH24 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  TT && emp 
|--
  “ (CanonicalGambit a b k) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (n : Int) ,
forall (PreH1 : (1 <= ((n - 1) - k))) (PreH2 : (((n - 1) - k) < (n - 1))) (PreH3 : ((n - 1) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k > a)) (PreH11 : (k <= (n - 2))) (PreH12 : (b >= 2)) (PreH13 : (a ≠ (0 : Int))) (PreH14 : (k ≠ (0 : Int))) (PreH15 : (n = (a + b))) (PreH16 : ((0 : Int) <= a)) (PreH17 : (1 <= b)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : ((0 : Int) <= n)) (PreH22 : ((n + 1) < INT_MAX)) (PreH23 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH24 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (CanonicalGambit a b k)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (1 <= b)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((0 : Int) < k)) (PreH8 : ((0 : Int) < a)) (PreH9 : (2 <= b)) (PreH10 : (k <= (n - 2))) (PreH11 : (1 <= i)) (PreH12 : (i < j)) (PreH13 : (j < n)) (PreH14 : ((j - i) = k)) (PreH15 : (k > a)) (PreH16 : (j = (n - 1))) (PreH17 : (i = (j - k))) (PreH18 : (CanonicalGambit a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) ((@replace_Znth Int) (j) (49) (((@replace_Znth Int) (i) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))))
|--
  EX out : (Option ((List Int) × (List Int))), EX xs : (List Int), EX ys : (List Int), EX xbytes : (List Int), EX ybytes : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  a b k out) ” &&
  “ (out = ((@Option.some ((List Int) × (List Int))) (((@Prod.mk (List Int) (List Int)) (xs) (ys))))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (xs)) = (a + b)) ” &&
  “ (((@Zlength Int) (ys)) = (a + b)) ” &&
  “ (((@Zlength Int) (xbytes)) = (a + b)) ” &&
  “ (((@Zlength Int) (ybytes)) = (a + b)) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < (a + b))) -> (((Znth i_2 xbytes (0 : Int)) = ((Znth i_2 xs (0 : Int)) + 48)) ∧ ((Znth i_2 ybytes (0 : Int)) = ((Znth i_2 ys (0 : Int)) + 48)))) ”
  &&  (charArray.full x ((a + b) + 1) (xbytes ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full y ((a + b) + 1) (ybytes ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (1 <= b)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((0 : Int) < k)) (PreH8 : ((0 : Int) < a)) (PreH9 : (2 <= b)) (PreH10 : (k <= (n - 2))) (PreH11 : (1 <= i)) (PreH12 : (i < j)) (PreH13 : (j < n)) (PreH14 : ((j - i) = k)) (PreH15 : (k > a)) (PreH16 : (j = (n - 1))) (PreH17 : (i = (j - k))) (PreH18 : (CanonicalGambit a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) ((@replace_Znth Int) (j) (49) (((@replace_Znth Int) (i) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))))
|--
  EX xs : (List Int), EX ys : (List Int), EX xbytes : (List Int), EX ybytes : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  a b k ((@Option.some ((List Int) × (List Int))) (((@Prod.mk (List Int) (List Int)) (xs) (ys))))) ” &&
  “ (((@Zlength Int) (xs)) = (a + b)) ” &&
  “ (((@Zlength Int) (ys)) = (a + b)) ” &&
  “ (((@Zlength Int) (xbytes)) = (a + b)) ” &&
  “ (((@Zlength Int) (ybytes)) = (a + b)) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < (a + b))) -> (((Znth i_2 xbytes (0 : Int)) = ((Znth i_2 xs (0 : Int)) + 48)) ∧ ((Znth i_2 ybytes (0 : Int)) = ((Znth i_2 ys (0 : Int)) + 48)))) ”
  &&  (charArray.full x ((a + b) + 1) (xbytes ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full y ((a + b) + 1) (ybytes ++ ((0 : Int) :: (@List.nil Int))))
)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (1 <= b)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((0 : Int) < k)) (PreH8 : ((0 : Int) < a)) (PreH9 : (2 <= b)) (PreH10 : (k <= (n - 2))) (PreH11 : (1 <= i)) (PreH12 : (i < j)) (PreH13 : (j < n)) (PreH14 : ((j - i) = k)) (PreH15 : (k <= a)) (PreH16 : (i = (b - 1))) (PreH17 : (j = (i + k))) (PreH18 : (CanonicalGambit a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) ((@replace_Znth Int) (j) (49) (((@replace_Znth Int) (i) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))))
|--
  EX out : (Option ((List Int) × (List Int))), EX xs : (List Int), EX ys : (List Int), EX xbytes : (List Int), EX ybytes : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  a b k out) ” &&
  “ (out = ((@Option.some ((List Int) × (List Int))) (((@Prod.mk (List Int) (List Int)) (xs) (ys))))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (xs)) = (a + b)) ” &&
  “ (((@Zlength Int) (ys)) = (a + b)) ” &&
  “ (((@Zlength Int) (xbytes)) = (a + b)) ” &&
  “ (((@Zlength Int) (ybytes)) = (a + b)) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < (a + b))) -> (((Znth i_2 xbytes (0 : Int)) = ((Znth i_2 xs (0 : Int)) + 48)) ∧ ((Znth i_2 ybytes (0 : Int)) = ((Znth i_2 ys (0 : Int)) + 48)))) ”
  &&  (charArray.full x ((a + b) + 1) (xbytes ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full y ((a + b) + 1) (ybytes ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (1 <= b)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((0 : Int) < k)) (PreH8 : ((0 : Int) < a)) (PreH9 : (2 <= b)) (PreH10 : (k <= (n - 2))) (PreH11 : (1 <= i)) (PreH12 : (i < j)) (PreH13 : (j < n)) (PreH14 : ((j - i) = k)) (PreH15 : (k <= a)) (PreH16 : (i = (b - 1))) (PreH17 : (j = (i + k))) (PreH18 : (CanonicalGambit a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) ((@replace_Znth Int) (j) (49) (((@replace_Znth Int) (i) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))))
|--
  EX xs : (List Int), EX ys : (List Int), EX xbytes : (List Int), EX ybytes : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  a b k ((@Option.some ((List Int) × (List Int))) (((@Prod.mk (List Int) (List Int)) (xs) (ys))))) ” &&
  “ (((@Zlength Int) (xs)) = (a + b)) ” &&
  “ (((@Zlength Int) (ys)) = (a + b)) ” &&
  “ (((@Zlength Int) (xbytes)) = (a + b)) ” &&
  “ (((@Zlength Int) (ybytes)) = (a + b)) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < (a + b))) -> (((Znth i_2 xbytes (0 : Int)) = ((Znth i_2 xs (0 : Int)) + 48)) ∧ ((Znth i_2 ybytes (0 : Int)) = ((Znth i_2 ys (0 : Int)) + 48)))) ”
  &&  (charArray.full x ((a + b) + 1) (xbytes ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full y ((a + b) + 1) (ybytes ++ ((0 : Int) :: (@List.nil Int))))
)

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (k > (n - 2))) (PreH9 : (GambitImpossible a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  EX out : (Option ((List Int) × (List Int))),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  a b k out) ” &&
  “ (out = (@Option.none ((List Int) × (List Int)))) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (charArray.full_shape x ((a + b) + 1))
  ** (charArray.full_shape y ((a + b) + 1))
) ∨
(
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (k > (n - 2))) (PreH9 : (GambitImpossible a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  a b k (@Option.none ((List Int) × (List Int)))) ”
  &&  (charArray.full_shape x ((a + b) + 1))
  ** (charArray.full_shape y ((a + b) + 1))
)

noncomputable def solver_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (k > (n - 2))) (PreH9 : (GambitImpossible a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  a b k (@Option.none ((List Int) × (List Int)))) ”

noncomputable def solver_return_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (k > (n - 2))) (PreH9 : (GambitImpossible a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  (charArray.full_shape x ((a + b) + 1))
  ** (charArray.full_shape y ((a + b) + 1))

noncomputable def solver_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b < 2)) (PreH9 : (GambitImpossible a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  EX out : (Option ((List Int) × (List Int))),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  a b k out) ” &&
  “ (out = (@Option.none ((List Int) × (List Int)))) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (charArray.full_shape x ((a + b) + 1))
  ** (charArray.full_shape y ((a + b) + 1))
) ∨
(
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b < 2)) (PreH9 : (GambitImpossible a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  a b k (@Option.none ((List Int) × (List Int)))) ”
  &&  (charArray.full_shape x ((a + b) + 1))
  ** (charArray.full_shape y ((a + b) + 1))
)

noncomputable def solver_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b < 2)) (PreH9 : (GambitImpossible a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  a b k (@Option.none ((List Int) × (List Int)))) ”

noncomputable def solver_return_wit_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b < 2)) (PreH9 : (GambitImpossible a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  (charArray.full_shape x ((a + b) + 1))
  ** (charArray.full_shape y ((a + b) + 1))

noncomputable def solver_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (a = (0 : Int))) (PreH9 : (GambitImpossible a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  EX out : (Option ((List Int) × (List Int))),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  a b k out) ” &&
  “ (out = (@Option.none ((List Int) × (List Int)))) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (charArray.full_shape x ((a + b) + 1))
  ** (charArray.full_shape y ((a + b) + 1))
) ∨
(
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (a = (0 : Int))) (PreH9 : (GambitImpossible a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  (0 : Int) b k (@Option.none ((List Int) × (List Int)))) ”
  &&  (charArray.full_shape x ((a + b) + 1))
  ** (charArray.full_shape y ((a + b) + 1))
)

noncomputable def solver_return_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (a = (0 : Int))) (PreH9 : (GambitImpossible a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  (0 : Int) b k (@Option.none ((List Int) × (List Int)))) ”

noncomputable def solver_return_wit_5_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) < k)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (a = (0 : Int))) (PreH9 : (GambitImpossible a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  (charArray.full_shape x ((a + b) + 1))
  ** (charArray.full_shape y ((a + b) + 1))

noncomputable def solver_return_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : (k = (0 : Int))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (CanonicalGambit a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  EX out : (Option ((List Int) × (List Int))), EX xs : (List Int), EX ys : (List Int), EX xbytes : (List Int), EX ybytes : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  a b k out) ” &&
  “ (out = ((@Option.some ((List Int) × (List Int))) (((@Prod.mk (List Int) (List Int)) (xs) (ys))))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (xs)) = (a + b)) ” &&
  “ (((@Zlength Int) (ys)) = (a + b)) ” &&
  “ (((@Zlength Int) (xbytes)) = (a + b)) ” &&
  “ (((@Zlength Int) (ybytes)) = (a + b)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (a + b))) -> (((Znth i xbytes (0 : Int)) = ((Znth i xs (0 : Int)) + 48)) ∧ ((Znth i ybytes (0 : Int)) = ((Znth i ys (0 : Int)) + 48)))) ”
  &&  (charArray.full x ((a + b) + 1) (xbytes ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full y ((a + b) + 1) (ybytes ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : (k = (0 : Int))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (CanonicalGambit a b k)) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  EX xs : (List Int), EX ys : (List Int), EX xbytes : (List Int), EX ybytes : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.Spec  a b k ((@Option.some ((List Int) × (List Int))) (((@Prod.mk (List Int) (List Int)) (xs) (ys))))) ” &&
  “ (((@Zlength Int) (xs)) = (a + b)) ” &&
  “ (((@Zlength Int) (ys)) = (a + b)) ” &&
  “ (((@Zlength Int) (xbytes)) = (a + b)) ” &&
  “ (((@Zlength Int) (ybytes)) = (a + b)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (a + b))) -> (((Znth i xbytes (0 : Int)) = ((Znth i xs (0 : Int)) + 48)) ∧ ((Znth i ybytes (0 : Int)) = ((Znth i ys (0 : Int)) + 48)))) ”
  &&  (charArray.full x ((a + b) + 1) (xbytes ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full y ((a + b) + 1) (ybytes ++ ((0 : Int) :: (@List.nil Int))))
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= b)) ,
  (charArray.full x i ((@repeat_Z Int) (49) (i)))
  ** (charArray.undef_seg x i (n + 1))
  ** (charArray.undef_full y (n + 1))
|--
  “ (i < b) ” &&
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= b) ”
  &&  (((x + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg x (i + 1) (n + 1))
  ** (charArray.full x i ((@repeat_Z Int) (49) (i)))
  ** (charArray.undef_full y (n + 1))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)) ,
  (charArray.full x i (((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))))
  ** (charArray.undef_seg x i (n + 1))
  ** (charArray.undef_full y (n + 1))
|--
  “ (i < n) ” &&
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ (b <= i) ” &&
  “ (i <= n) ”
  &&  (((x + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg x (i + 1) (n + 1))
  ** (charArray.full x i (((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))))
  ** (charArray.undef_full y (n + 1))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (a + b))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (1 <= b)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)) ,
  (charArray.full x i (((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))))
  ** (charArray.undef_seg x i (n + 1))
  ** (charArray.undef_full y (n + 1))
|--
  “ (i >= n) ” &&
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ (b <= i) ” &&
  “ (i <= n) ”
  &&  (((x + (n * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_missing_i x n i (n + 1))
  ** (charArray.full x i (((@repeat_Z Int) (49) (b)) ++ ((@repeat_Z Int) (48) ((i - b)))))
  ** (charArray.undef_full y (n + 1))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (n = (a + b))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (1 <= b)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : ((n + 1) < INT_MAX)) (PreH9 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH10 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.undef_full y (n + 1))
|--
  “ ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))) ” &&
  “ (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1)) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((n + 1) < INT_MAX) ” &&
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((n + 1) < INT_MAX) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))) ” &&
  “ (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1)) ”
  &&  (charArray.undef_full y (n + 1))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (1 <= (b - 1))) (PreH2 : ((b - 1) < ((b - 1) + k))) (PreH3 : (((b - 1) + k) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k <= a)) (PreH11 : (k <= (n - 2))) (PreH12 : (b >= 2)) (PreH13 : (a ≠ (0 : Int))) (PreH14 : (k ≠ (0 : Int))) (PreH15 : (n = (a + b))) (PreH16 : ((0 : Int) <= a)) (PreH17 : (1 <= b)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : ((0 : Int) <= n)) (PreH22 : ((n + 1) < INT_MAX)) (PreH23 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH24 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ (1 <= (b - 1)) ” &&
  “ ((b - 1) < ((b - 1) + k)) ” &&
  “ (((b - 1) + k) < n) ” &&
  “ (k <= INT_MAX) ” &&
  “ (b <= INT_MAX) ” &&
  “ (a <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (b >= INT_MIN) ” &&
  “ (a >= INT_MIN) ” &&
  “ (k <= a) ” &&
  “ (k <= (n - 2)) ” &&
  “ (b >= 2) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (k ≠ (0 : Int)) ” &&
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((n + 1) < INT_MAX) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))) ” &&
  “ (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1)) ”
  &&  (((y + ((b - 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i y (b - 1) (0 : Int) (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (1 <= ((n - 1) - k))) (PreH2 : (((n - 1) - k) < (n - 1))) (PreH3 : ((n - 1) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k > a)) (PreH11 : (k <= (n - 2))) (PreH12 : (b >= 2)) (PreH13 : (a ≠ (0 : Int))) (PreH14 : (k ≠ (0 : Int))) (PreH15 : (n = (a + b))) (PreH16 : ((0 : Int) <= a)) (PreH17 : (1 <= b)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : ((0 : Int) <= n)) (PreH22 : ((n + 1) < INT_MAX)) (PreH23 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH24 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ (1 <= ((n - 1) - k)) ” &&
  “ (((n - 1) - k) < (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (k <= INT_MAX) ” &&
  “ (b <= INT_MAX) ” &&
  “ (a <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (b >= INT_MIN) ” &&
  “ (a >= INT_MIN) ” &&
  “ (k > a) ” &&
  “ (k <= (n - 2)) ” &&
  “ (b >= 2) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (k ≠ (0 : Int)) ” &&
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((n + 1) < INT_MAX) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))) ” &&
  “ (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1)) ”
  &&  (((y + (((n - 1) - k) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i y ((n - 1) - k) (0 : Int) (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (1 <= (b - 1))) (PreH2 : ((b - 1) < ((b - 1) + k))) (PreH3 : (((b - 1) + k) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k <= a)) (PreH11 : (k <= (n - 2))) (PreH12 : (b >= 2)) (PreH13 : (a ≠ (0 : Int))) (PreH14 : (k ≠ (0 : Int))) (PreH15 : (n = (a + b))) (PreH16 : ((0 : Int) <= a)) (PreH17 : (1 <= b)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : ((0 : Int) <= n)) (PreH22 : ((n + 1) < INT_MAX)) (PreH23 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH24 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) ((@replace_Znth Int) ((b - 1)) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ (1 <= (b - 1)) ” &&
  “ ((b - 1) < ((b - 1) + k)) ” &&
  “ (((b - 1) + k) < n) ” &&
  “ (k <= INT_MAX) ” &&
  “ (b <= INT_MAX) ” &&
  “ (a <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (b >= INT_MIN) ” &&
  “ (a >= INT_MIN) ” &&
  “ (k <= a) ” &&
  “ (k <= (n - 2)) ” &&
  “ (b >= 2) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (k ≠ (0 : Int)) ” &&
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((n + 1) < INT_MAX) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))) ” &&
  “ (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1)) ”
  &&  (((y + (((b - 1) + k) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i y ((b - 1) + k) (0 : Int) (n + 1) ((@replace_Znth Int) ((b - 1)) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (k : Int) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : (1 <= ((n - 1) - k))) (PreH2 : (((n - 1) - k) < (n - 1))) (PreH3 : ((n - 1) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k > a)) (PreH11 : (k <= (n - 2))) (PreH12 : (b >= 2)) (PreH13 : (a ≠ (0 : Int))) (PreH14 : (k ≠ (0 : Int))) (PreH15 : (n = (a + b))) (PreH16 : ((0 : Int) <= a)) (PreH17 : (1 <= b)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : ((0 : Int) <= n)) (PreH22 : ((n + 1) < INT_MAX)) (PreH23 : ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) (PreH24 : (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1))) ,
  (charArray.full y (n + 1) ((@replace_Znth Int) (((n - 1) - k)) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))
|--
  “ (1 <= ((n - 1) - k)) ” &&
  “ (((n - 1) - k) < (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (k <= INT_MAX) ” &&
  “ (b <= INT_MAX) ” &&
  “ (a <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (b >= INT_MIN) ” &&
  “ (a >= INT_MIN) ” &&
  “ (k > a) ” &&
  “ (k <= (n - 2)) ” &&
  “ (b >= 2) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (k ≠ (0 : Int)) ” &&
  “ (n = (a + b)) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (1 <= b) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((n + 1) < INT_MAX) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int))))) ” &&
  “ (((@Zlength Int) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))) = (n + 1)) ”
  &&  (((y + ((n - 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i y (n - 1) (0 : Int) (n + 1) ((@replace_Znth Int) (((n - 1) - k)) (48) ((((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))))
  ** (charArray.full x (n + 1) (((@repeat_Z Int) (49) (b)) ++ (((@repeat_Z Int) (48) (a)) ++ ((0 : Int) :: (@List.nil Int)))))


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
  proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_3 : solver_entail_wit_7_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)
  proof_of_solver_return_wit_4 : solver_return_wit_4 (programVariables := programVariables)
  proof_of_solver_return_wit_5 : solver_return_wit_5 (programVariables := programVariables)
  proof_of_solver_return_wit_6 : solver_return_wit_6 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_goal
