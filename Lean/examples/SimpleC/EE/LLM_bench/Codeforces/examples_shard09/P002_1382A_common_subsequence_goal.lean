import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.stddef_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_lib

import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.stddef_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P002_1382A_common_subsequence_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (m = ((@Zlength Int) (right)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH9 : ((0 : Int) <= (sizeof(CHAR) * 1001))) (PreH10 : ((sizeof(CHAR) * 1001) < INT_MAX)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full a n left)
  ** (intArray.full b m right)
  ** (charArray.undef_full (( &( "seen" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 1001))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (m = ((@Zlength Int) (right)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH9 : ((0 : Int) <= (sizeof(CHAR) * 1001))) (PreH10 : ((sizeof(CHAR) * 1001) < INT_MAX)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full a n left)
  ** (intArray.full b m right)
  ** (charArray.undef_full (( &( "seen" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 1001))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (( &( "seen" ) ) + ((0 : Int) * sizeof(CHAR))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= (sizeof(CHAR) * 1001))) (PreH11 : ((sizeof(CHAR) * 1001) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.full (( &( "seen" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 1001) ((@repeat_Z Int) ((0 : Int)) ((sizeof(CHAR) * 1001))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full a n left)
  ** (intArray.full b m right)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  (charArray.full ( &( "seen" ) ) 1001 ((@replace_Znth Int) ((Znth i left (0 : Int))) (1) (seen_l)))
  ** (intArray.full a n left)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full b m right)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  (charArray.full ( &( "seen" ) ) 1001 ((@replace_Znth Int) ((Znth i left (0 : Int))) (1) (seen_l)))
  ** (intArray.full a n left)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full b m right)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  (intArray.full a n left)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full b m right)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full a n left)
  ** (intArray.full b m right)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (j : Int) ,
forall (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth (Znth k right (0 : Int)) seen_l (0 : Int)) = (0 : Int)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full a n left)
  ** (intArray.full b m right)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth (Znth k right (0 : Int)) seen_l (0 : Int)) = (0 : Int)))) (PreH17 : ((Znth (Znth j right (0 : Int)) seen_l (0 : Int)) = (0 : Int))) ,
  (charArray.full ( &( "seen" ) ) 1001 seen_l)
  ** (intArray.full b m right)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n left)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth (Znth k right (0 : Int)) seen_l (0 : Int)) = (0 : Int)))) (PreH17 : ((Znth (Znth j right (0 : Int)) seen_l (0 : Int)) = (0 : Int))) ,
  (charArray.full ( &( "seen" ) ) 1001 seen_l)
  ** (intArray.full b m right)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n left)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) <= 1000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) <= 1000)))) (PreH7 : (n = ((@Zlength Int) (left)))) (PreH8 : (m = ((@Zlength Int) (right)))) ,
  (charArray.undef_full ( &( "seen" ) ) 1001)
  ** (intArray.full a n left)
  ** (intArray.full b m right)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (m = ((@Zlength Int) (right))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000))) ” &&
  “ ((0 : Int) <= (sizeof(CHAR) * 1001)) ” &&
  “ ((sizeof(CHAR) * 1001) < INT_MAX) ”
  &&  (intArray.full a n left)
  ** (intArray.full b m right)
  ** (charArray.undef_full (( &( "seen" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 1001))
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) <= 1000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) <= 1000)))) (PreH7 : (n = ((@Zlength Int) (left)))) (PreH8 : (m = ((@Zlength Int) (right)))) ,
  (charArray.undef_full ( &( "seen" ) ) 1001)
|--
  (charArray.undef_full (( &( "seen" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 1001))
)

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) <= 1000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) <= 1000)))) (PreH7 : (n = ((@Zlength Int) (left)))) (PreH8 : (m = ((@Zlength Int) (right)))) ,
  (charArray.undef_full ( &( "seen" ) ) 1001)
|--
  (charArray.undef_full (( &( "seen" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 1001))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (( &( "seen" ) ) + ((0 : Int) * sizeof(CHAR))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= (sizeof(CHAR) * 1001))) (PreH11 : ((sizeof(CHAR) * 1001) < INT_MAX)) ,
  (charArray.full (( &( "seen" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 1001) ((@repeat_Z Int) ((0 : Int)) ((sizeof(CHAR) * 1001))))
  ** (intArray.full a n left)
  ** (intArray.full b m right)
|--
  EX seen_l : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (m = ((@Zlength Int) (right))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (seen_l)) = 1001) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1)) ” &&
  “ forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) ∧ ((Znth k left (0 : Int)) = v))) ”
  &&  (intArray.full a n left)
  ** (intArray.full b m right)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (( &( "seen" ) ) + ((0 : Int) * sizeof(CHAR))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= (sizeof(CHAR) * 1001))) (PreH11 : ((sizeof(CHAR) * 1001) < INT_MAX)) ,
  (charArray.full (( &( "seen" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 1001) ((@repeat_Z Int) ((0 : Int)) ((sizeof(CHAR) * 1001))))
|--
  EX seen_l : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (m = ((@Zlength Int) (right))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (seen_l)) = 1001) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1)) ” &&
  “ forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) ∧ ((Znth k left (0 : Int)) = v))) ”
  &&  (charArray.full ( &( "seen" ) ) 1001 seen_l)
)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  (charArray.full ( &( "seen" ) ) 1001 ((@replace_Znth Int) ((Znth i left (0 : Int))) (1) (seen_l)))
  ** (intArray.full a n left)
  ** (intArray.full b m right)
|--
  EX seen_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (m = ((@Zlength Int) (right))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 1001) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l_2 (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l_2 (0 : Int)) = 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth (Znth k left (0 : Int)) seen_l_2 (0 : Int)) = 1)) ” &&
  “ forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l_2 (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) ∧ ((Znth k left (0 : Int)) = v))) ”
  &&  (intArray.full a n left)
  ** (intArray.full b m right)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l_2)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  TT && emp 
|--
  “ forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v ((@replace_Znth Int) ((Znth i left (0 : Int))) (1) (seen_l)) (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) ∧ ((Znth k left (0 : Int)) = v))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth (Znth k left (0 : Int)) ((@replace_Znth Int) ((Znth i left (0 : Int))) (1) (seen_l)) (0 : Int)) = 1)) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v ((@replace_Znth Int) ((Znth i left (0 : Int))) (1) (seen_l)) (0 : Int)) = (0 : Int)) ∨ ((Znth v ((@replace_Znth Int) ((Znth i left (0 : Int))) (1) (seen_l)) (0 : Int)) = 1))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth i left (0 : Int))) (1) (seen_l)))) = 1001) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v ((@replace_Znth Int) ((Znth i left (0 : Int))) (1) (seen_l)) (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) ∧ ((Znth k left (0 : Int)) = v)))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth (Znth k left (0 : Int)) ((@replace_Znth Int) ((Znth i left (0 : Int))) (1) (seen_l)) (0 : Int)) = 1))

noncomputable def solver_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v ((@replace_Znth Int) ((Znth i left (0 : Int))) (1) (seen_l)) (0 : Int)) = (0 : Int)) ∨ ((Znth v ((@replace_Znth Int) ((Znth i left (0 : Int))) (1) (seen_l)) (0 : Int)) = 1)))

noncomputable def solver_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((Znth i left (0 : Int))) (1) (seen_l)))) = 1001)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  (intArray.full a n left)
  ** (intArray.full b m right)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l)
|--
  EX seen_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (m = ((@Zlength Int) (right))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 1001) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l_2 (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l_2 (0 : Int)) = 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l_2 (0 : Int)) = 1)) ” &&
  “ forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l_2 (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth (Znth k right (0 : Int)) seen_l_2 (0 : Int)) = (0 : Int))) ”
  &&  (intArray.full a n left)
  ** (intArray.full b m right)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l_2)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth (Znth k right (0 : Int)) seen_l (0 : Int)) = (0 : Int))) ” &&
  “ forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth (Znth k right (0 : Int)) seen_l (0 : Int)) = (0 : Int)))

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v)))

noncomputable def solver_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth (Znth k right (0 : Int)) seen_l (0 : Int)) = (0 : Int)))) (PreH17 : ((Znth (Znth j right (0 : Int)) seen_l (0 : Int)) = (0 : Int))) ,
  (charArray.full ( &( "seen" ) ) 1001 seen_l)
  ** (intArray.full b m right)
  ** (intArray.full a n left)
|--
  EX seen_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (m = ((@Zlength Int) (right))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= m) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 1001) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l_2 (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l_2 (0 : Int)) = 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l_2 (0 : Int)) = 1)) ” &&
  “ forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l_2 (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (j + 1))) -> ((Znth (Znth k right (0 : Int)) seen_l_2 (0 : Int)) = (0 : Int))) ”
  &&  (intArray.full a n left)
  ** (intArray.full b m right)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l_2)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (j : Int) ,
forall (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth (Znth k right (0 : Int)) seen_l (0 : Int)) = (0 : Int)))) ,
  (intArray.full a n left)
  ** (intArray.full b m right)
|--
  (EX out : (Option (List Int)),
  “ (Spec left right out) ” &&
  “ (out = (@Option.none (List Int))) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (intArray.full a n left)
  ** (intArray.full b m right))
  ||
  (EX out_2 : (Option (List Int)),
  “ (Spec left right out_2) ” &&
  “ (out_2 = ((@Option.some (List Int)) (((0 : Int) :: (@List.nil Int))))) ”
  &&  (intArray.full a n left)
  ** (intArray.full b m right))

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth (Znth k right (0 : Int)) seen_l (0 : Int)) = (0 : Int)))) (PreH17 : ((Znth (Znth j right (0 : Int)) seen_l (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full b m right)
  ** (intArray.full a n left)
|--
  (EX out : (Option (List Int)),
  “ (Spec left right out) ” &&
  “ (out = (@Option.none (List Int))) ” &&
  “ ((Znth j right (0 : Int)) = (0 : Int)) ”
  &&  (intArray.full a n left)
  ** (intArray.full b m right))
  ||
  (EX out_2 : (Option (List Int)),
  “ (Spec left right out_2) ” &&
  “ (out_2 = ((@Option.some (List Int)) (((Znth j right (0 : Int)) :: (@List.nil Int))))) ”
  &&  (intArray.full a n left)
  ** (intArray.full b m right))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (m = ((@Zlength Int) (right)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH9 : ((0 : Int) <= (sizeof(CHAR) * 1001))) (PreH10 : ((sizeof(CHAR) * 1001) < INT_MAX)) ,
  (intArray.full a n left)
  ** (intArray.full b m right)
  ** (charArray.undef_full (( &( "seen" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 1001))
|--
  “ ((0 : Int) <= (sizeof(CHAR) * 1001)) ” &&
  “ ((sizeof(CHAR) * 1001) < INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 127) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (m = ((@Zlength Int) (right))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000))) ” &&
  “ ((0 : Int) <= (sizeof(CHAR) * 1001)) ” &&
  “ ((sizeof(CHAR) * 1001) < INT_MAX) ”
  &&  (charArray.undef_full (( &( "seen" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 1001))
  ** (intArray.full a n left)
  ** (intArray.full b m right)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  (intArray.full a n left)
  ** (intArray.full b m right)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (m = ((@Zlength Int) (right))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (seen_l)) = 1001) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1)) ” &&
  “ forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i left (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n left)
  ** (intArray.full b m right)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v)))) ,
  (intArray.full a n left)
  ** (intArray.full b m right)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (m = ((@Zlength Int) (right))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (seen_l)) = 1001) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1)) ” &&
  “ forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ ((Znth k left (0 : Int)) = v))) ”
  &&  (((( &( "seen" ) ) + ((Znth i left (0 : Int)) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i ( &( "seen" ) ) (Znth i left (0 : Int)) (0 : Int) 1001 seen_l)
  ** (intArray.full a n left)
  ** (intArray.full b m right)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth (Znth k right (0 : Int)) seen_l (0 : Int)) = (0 : Int)))) ,
  (intArray.full a n left)
  ** (intArray.full b m right)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l)
|--
  “ (j < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (m = ((@Zlength Int) (right))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= m) ” &&
  “ (((@Zlength Int) (seen_l)) = 1001) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1)) ” &&
  “ forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth (Znth k right (0 : Int)) seen_l (0 : Int)) = (0 : Int))) ”
  &&  (((b + (j * sizeof(INT)))) # Int |-> ((Znth j right (0 : Int))))
  ** (intArray.missing_i b j (0 : Int) m right)
  ** (intArray.full a n left)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth (Znth k right (0 : Int)) seen_l (0 : Int)) = (0 : Int)))) ,
  (intArray.full b m right)
  ** (intArray.full a n left)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l)
|--
  “ (j < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (m = ((@Zlength Int) (right))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= m) ” &&
  “ (((@Zlength Int) (seen_l)) = 1001) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1)) ” &&
  “ forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth (Znth k right (0 : Int)) seen_l (0 : Int)) = (0 : Int))) ”
  &&  (((( &( "seen" ) ) + ((Znth j right (0 : Int)) * sizeof(CHAR)))) # Char |-> ((Znth (Znth j right (0 : Int)) seen_l (0 : Int))))
  ** (charArray.missing_i ( &( "seen" ) ) (Znth j right (0 : Int)) (0 : Int) 1001 seen_l)
  ** (intArray.full b m right)
  ** (intArray.full a n left)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (seen_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Int) (left)))) (PreH7 : (m = ((@Zlength Int) (right)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Int) (seen_l)) = 1001)) (PreH13 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1))) (PreH15 : forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth (Znth k right (0 : Int)) seen_l (0 : Int)) = (0 : Int)))) (PreH17 : ((Znth (Znth j right (0 : Int)) seen_l (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "seen" ) ) 1001 seen_l)
  ** (intArray.full b m right)
  ** (intArray.full a n left)
|--
  “ (j < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (m = ((@Zlength Int) (right))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k left (0 : Int))) ∧ ((Znth k left (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k right (0 : Int))) ∧ ((Znth k right (0 : Int)) <= 1000))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= m) ” &&
  “ (((@Zlength Int) (seen_l)) = 1001) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < 1001)) -> (((Znth v seen_l (0 : Int)) = (0 : Int)) ∨ ((Znth v seen_l (0 : Int)) = 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth (Znth k left (0 : Int)) seen_l (0 : Int)) = 1)) ” &&
  “ forall (v : Int), (((((0 : Int) <= v) ∧ (v < 1001)) ∧ ((Znth v seen_l (0 : Int)) = 1)) -> exists (k : Int), ((((0 : Int) <= k) ∧ (k < n)) ∧ ((Znth k left (0 : Int)) = v))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth (Znth k right (0 : Int)) seen_l (0 : Int)) = (0 : Int))) ” &&
  “ ((Znth (Znth j right (0 : Int)) seen_l (0 : Int)) ≠ (0 : Int)) ”
  &&  (((b + (j * sizeof(INT)))) # Int |-> ((Znth j right (0 : Int))))
  ** (intArray.missing_i b j (0 : Int) m right)
  ** (charArray.full ( &( "seen" ) ) 1001 seen_l)
  ** (intArray.full a n left)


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
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_goal
