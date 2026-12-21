import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P004_2008B_square_or_not_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Int) (bits)) = n)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i bits (0 : Int)) = 48) ∨ ((Znth i bits (0 : Int)) = 49)))) (PreH5 : (Pre bits)) ,
  ((( &( "r" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full s n bits)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Int) (bits)) = n)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH5 : (Pre bits)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r <= 447)) (PreH8 : ((r * r) <= n)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (charArray.full s n bits)
|--
  “ (((r + 1) * (r + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((r + 1) * (r + 1))) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Int) (bits)) = n)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH5 : (Pre bits)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r <= 447)) (PreH8 : ((r * r) <= n)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (charArray.full s n bits)
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Int) (bits)) = n)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH5 : (Pre bits)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r <= 447)) (PreH8 : ((r * r) <= n)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (charArray.full s n bits)
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Int) (bits)) = n)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH5 : (Pre bits)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r <= 447)) (PreH8 : ((r * r) <= n)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (charArray.full s n bits)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Int) (bits)) = n)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH5 : (Pre bits)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r <= 447)) (PreH8 : ((r * r) <= n)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (charArray.full s n bits)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) ,
forall (PreH1 : (((r + 1) * (r + 1)) <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) <= n)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (charArray.full s n bits)
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) ,
forall (PreH1 : (((r + 1) * (r + 1)) <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) <= n)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (charArray.full s n bits)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) ,
forall (PreH1 : (((r + 1) * (r + 1)) > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) <= n)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (charArray.full s n bits)
|--
  “ ((r * r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r * r)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) ,
forall (PreH1 : ((r * r) ≠ n)) (PreH2 : (((r + 1) * (r + 1)) > n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (bits)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH7 : (Pre bits)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r <= 447)) (PreH10 : ((r * r) <= n)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (charArray.full s n bits)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) ,
forall (PreH1 : ((r * r) = n)) (PreH2 : (((r + 1) * (r + 1)) > n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (bits)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH7 : (Pre bits)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r <= 447)) (PreH10 : ((r * r) <= n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (charArray.full s n bits)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : (1 <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= r)) (PreH12 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n bits)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : (1 <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < r)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= r)) (PreH14 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH15 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "border" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : (j < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (bits)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH7 : (Pre bits)) (PreH8 : (1 <= r)) (PreH9 : (r <= 447)) (PreH10 : ((r * r) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < r)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= r)) (PreH15 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH16 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "border" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ ((r - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r - 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : (j < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (bits)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH7 : (Pre bits)) (PreH8 : (1 <= r)) (PreH9 : (r <= 447)) (PreH10 : ((r * r) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < r)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= r)) (PreH15 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH16 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "border" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i ≠ (r - 1))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (bits)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH8 : (Pre bits)) (PreH9 : (1 <= r)) (PreH10 : (r <= 447)) (PreH11 : ((r * r) = n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < r)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= r)) (PreH16 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH17 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "border" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (r - 1))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (j < r)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (bits)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH9 : (Pre bits)) (PreH10 : (1 <= r)) (PreH11 : (r <= 447)) (PreH12 : ((r * r) = n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < r)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= r)) (PreH17 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH18 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "border" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ ((r - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r - 1)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (r - 1))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (j < r)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (bits)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH9 : (Pre bits)) (PreH10 : (1 <= r)) (PreH11 : (r <= 447)) (PreH12 : ((r * r) = n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < r)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= r)) (PreH17 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH18 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "border" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (r - 1))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (j < r)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (bits)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH9 : (Pre bits)) (PreH10 : (1 <= r)) (PreH11 : (r <= 447)) (PreH12 : ((r * r) = n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < r)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= r)) (PreH17 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH18 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "want" ) )) # Char |->_)
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (j < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (bits)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH7 : (Pre bits)) (PreH8 : (1 <= r)) (PreH9 : (r <= 447)) (PreH10 : ((r * r) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < r)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= r)) (PreH15 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH16 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "want" ) )) # Char |->_)
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i = (r - 1))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (bits)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH8 : (Pre bits)) (PreH9 : (1 <= r)) (PreH10 : (r <= 447)) (PreH11 : ((r * r) = n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < r)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= r)) (PreH16 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH17 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "want" ) )) # Char |->_)
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = (r - 1))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (r - 1))) (PreH4 : (i ≠ (0 : Int))) (PreH5 : (j < r)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (bits)) = n)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH10 : (Pre bits)) (PreH11 : (1 <= r)) (PreH12 : (r <= 447)) (PreH13 : ((r * r) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < r)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= r)) (PreH18 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH19 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "want" ) )) # Char |->_)
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ (r - 1))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (r - 1))) (PreH4 : (i ≠ (0 : Int))) (PreH5 : (j < r)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (bits)) = n)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH10 : (Pre bits)) (PreH11 : (1 <= r)) (PreH12 : (r <= 447)) (PreH13 : ((r * r) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < r)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= r)) (PreH18 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH19 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "want" ) )) # Char |->_)
  ** ((( &( "border" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ (48 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 48) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (j ≠ (r - 1))) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (48))
  ** ((( &( "border" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)
|--
  “ (((i * r) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * r) + j)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : (1 <= INT_MAX)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (j = (r - 1))) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)
|--
  “ (((i * r) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * r) + j)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : (1 <= INT_MAX)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (i = (r - 1))) (PreH6 : (i ≠ (0 : Int))) (PreH7 : (j < r)) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (((@Zlength Int) (bits)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH12 : (Pre bits)) (PreH13 : (1 <= r)) (PreH14 : (r <= 447)) (PreH15 : ((r * r) = n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < r)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= r)) (PreH20 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH21 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)
|--
  “ (((i * r) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * r) + j)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : (1 <= INT_MAX)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (i = (0 : Int))) (PreH6 : (j < r)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (bits)) = n)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH11 : (Pre bits)) (PreH12 : (1 <= r)) (PreH13 : (r <= 447)) (PreH14 : ((r * r) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < r)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= r)) (PreH19 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH20 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)
|--
  “ (((i * r) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * r) + j)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : (1 <= INT_MAX)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (j = (0 : Int))) (PreH6 : (i ≠ (r - 1))) (PreH7 : (i ≠ (0 : Int))) (PreH8 : (j < r)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (((@Zlength Int) (bits)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH13 : (Pre bits)) (PreH14 : (1 <= r)) (PreH15 : (r <= 447)) (PreH16 : ((r * r) = n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < r)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= r)) (PreH21 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH22 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)
|--
  “ (((i * r) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * r) + j)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (j ≠ (r - 1))) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (48))
  ** ((( &( "border" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)
|--
  “ ((i * r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * r)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : (1 <= INT_MAX)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (j = (r - 1))) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)
|--
  “ ((i * r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * r)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : (1 <= INT_MAX)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (i = (r - 1))) (PreH6 : (i ≠ (0 : Int))) (PreH7 : (j < r)) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (((@Zlength Int) (bits)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH12 : (Pre bits)) (PreH13 : (1 <= r)) (PreH14 : (r <= 447)) (PreH15 : ((r * r) = n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < r)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= r)) (PreH20 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH21 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)
|--
  “ ((i * r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * r)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : (1 <= INT_MAX)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (i = (0 : Int))) (PreH6 : (j < r)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (bits)) = n)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH11 : (Pre bits)) (PreH12 : (1 <= r)) (PreH13 : (r <= 447)) (PreH14 : ((r * r) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < r)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= r)) (PreH19 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH20 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)
|--
  “ ((i * r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * r)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : (1 <= INT_MAX)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (j = (0 : Int))) (PreH6 : (i ≠ (r - 1))) (PreH7 : (i ≠ (0 : Int))) (PreH8 : (j < r)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (((@Zlength Int) (bits)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH13 : (Pre bits)) (PreH14 : (1 <= r)) (PreH15 : (r <= 447)) (PreH16 : ((r * r) = n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < r)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= r)) (PreH21 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH22 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)
|--
  “ ((i * r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * r)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (0 : Int))) (PreH7 : (j < r)) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (((@Zlength Int) (bits)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH12 : (Pre bits)) (PreH13 : (1 <= r)) (PreH14 : (r <= 447)) (PreH15 : ((r * r) = n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < r)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= r)) (PreH20 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH21 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (r - 1))) (PreH7 : (i ≠ (0 : Int))) (PreH8 : (j < r)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (((@Zlength Int) (bits)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH13 : (Pre bits)) (PreH14 : (1 <= r)) (PreH15 : (r <= 447)) (PreH16 : ((r * r) = n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < r)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= r)) (PreH21 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH22 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 48)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (j ≠ (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (48))
  ** ((( &( "border" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : (1 <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < r)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= r)) (PreH14 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH15 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n bits)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : (1 <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < r)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= r)) (PreH14 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH15 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n bits)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (0 : Int))) (PreH7 : (j < r)) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (((@Zlength Int) (bits)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH12 : (Pre bits)) (PreH13 : (1 <= r)) (PreH14 : (r <= 447)) (PreH15 : ((r * r) = n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < r)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= r)) (PreH20 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH21 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (0 : Int))) (PreH7 : (j < r)) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (((@Zlength Int) (bits)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH12 : (Pre bits)) (PreH13 : (1 <= r)) (PreH14 : (r <= 447)) (PreH15 : ((r * r) = n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < r)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= r)) (PreH20 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH21 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (r - 1))) (PreH7 : (i ≠ (0 : Int))) (PreH8 : (j < r)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (((@Zlength Int) (bits)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH13 : (Pre bits)) (PreH14 : (1 <= r)) (PreH15 : (r <= 447)) (PreH16 : ((r * r) = n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < r)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= r)) (PreH21 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH22 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (r - 1))) (PreH7 : (i ≠ (0 : Int))) (PreH8 : (j < r)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (((@Zlength Int) (bits)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH13 : (Pre bits)) (PreH14 : (1 <= r)) (PreH15 : (r <= 447)) (PreH16 : ((r * r) = n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < r)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= r)) (PreH21 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH22 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 48)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (j ≠ (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 48)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (j ≠ (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : (1 <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= r)) (PreH12 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (charArray.full s n bits)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Int) (bits)) = n)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i bits (0 : Int)) = 48) ∨ ((Znth i bits (0 : Int)) = 49)))) (PreH5 : (Pre bits)) ,
  (charArray.full s n bits)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 447) ” &&
  “ (((0 : Int) * (0 : Int)) <= n) ”
  &&  (charArray.full s n bits)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) ,
forall (PreH1 : (((r + 1) * (r + 1)) <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) <= n)) ,
  (charArray.full s n bits)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= 447) ” &&
  “ (((r + 1) * (r + 1)) <= n) ”
  &&  (charArray.full s n bits)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) ,
forall (PreH1 : ((r * r) = n)) (PreH2 : (((r + 1) * (r + 1)) > n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (bits)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH7 : (Pre bits)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r <= 447)) (PreH10 : ((r * r) <= n)) ,
  (charArray.full s n bits)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < (0 : Int))) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) ,
forall (PreH1 : ((r * r) = n)) (PreH2 : (((r + 1) * (r + 1)) > n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (bits)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH7 : (Pre bits)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r <= 447)) (PreH10 : ((r * r) <= n)) ,
  TT && emp 
|--
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < (0 : Int))) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) ,
forall (PreH1 : ((r * r) = n)) (PreH2 : (((r + 1) * (r + 1)) > n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (bits)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH7 : (Pre bits)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r <= 447)) (PreH10 : ((r * r) <= n)) ,
  forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < (0 : Int))) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : (1 <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= r)) (PreH12 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < (0 : Int))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : (1 <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= r)) (PreH12 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < (0 : Int))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : (1 <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= r)) (PreH12 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) ,
  forall (y : Int), ((((0 : Int) <= y) ∧ (y < (0 : Int))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (r - 1))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (j < r)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (bits)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH9 : (Pre bits)) (PreH10 : (1 <= r)) (PreH11 : (r <= 447)) (PreH12 : ((r * r) = n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < r)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= r)) (PreH17 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH18 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ ((0 : Int) <= ((i * r) + j)) ” &&
  “ (((i * r) + j) < n) ” &&
  “ (1 <= INT_MAX) ” &&
  “ (1 >= INT_MIN) ” &&
  “ (j = (0 : Int)) ” &&
  “ (i ≠ (r - 1)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (j < r) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (r <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (1 <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (r >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (1 >= INT_MIN)) (PreH11 : (j = (0 : Int))) (PreH12 : (i ≠ (r - 1))) (PreH13 : (i ≠ (0 : Int))) (PreH14 : (j < r)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (((@Zlength Int) (bits)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH19 : (Pre bits)) (PreH20 : (1 <= r)) (PreH21 : (r <= 447)) (PreH22 : ((r * r) = n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < r)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= r)) (PreH27 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH28 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ (((i * r) + (0 : Int)) < (r * r)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (r <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (1 <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (r >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (1 >= INT_MIN)) (PreH11 : (j = (0 : Int))) (PreH12 : (i ≠ (r - 1))) (PreH13 : (i ≠ (0 : Int))) (PreH14 : (j < r)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (((@Zlength Int) (bits)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH19 : (Pre bits)) (PreH20 : (1 <= r)) (PreH21 : (r <= 447)) (PreH22 : ((r * r) = n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < r)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= r)) (PreH27 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH28 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (((i * r) + (0 : Int)) < (r * r))

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (j < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (bits)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH7 : (Pre bits)) (PreH8 : (1 <= r)) (PreH9 : (r <= 447)) (PreH10 : ((r * r) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < r)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= r)) (PreH15 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH16 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ ((0 : Int) <= ((i * r) + j)) ” &&
  “ (((i * r) + j) < n) ” &&
  “ (1 <= INT_MAX) ” &&
  “ (1 >= INT_MIN) ” &&
  “ (i = (0 : Int)) ” &&
  “ (j < r) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)

noncomputable def solver_entail_wit_5_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i = (r - 1))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (bits)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH8 : (Pre bits)) (PreH9 : (1 <= r)) (PreH10 : (r <= 447)) (PreH11 : ((r * r) = n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < r)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= r)) (PreH16 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH17 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ ((0 : Int) <= ((i * r) + j)) ” &&
  “ (((i * r) + j) < n) ” &&
  “ (1 <= INT_MAX) ” &&
  “ (1 >= INT_MIN) ” &&
  “ (i = (r - 1)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (j < r) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (r <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (1 <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (r >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (1 >= INT_MIN)) (PreH11 : (i = (r - 1))) (PreH12 : (i ≠ (0 : Int))) (PreH13 : (j < r)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (((@Zlength Int) (bits)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH18 : (Pre bits)) (PreH19 : (1 <= r)) (PreH20 : (r <= 447)) (PreH21 : ((r * r) = n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < r)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= r)) (PreH26 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH27 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ ((((r - 1) * r) + j) < (r * r)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (r <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (1 <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (r >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (1 >= INT_MIN)) (PreH11 : (i = (r - 1))) (PreH12 : (i ≠ (0 : Int))) (PreH13 : (j < r)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (((@Zlength Int) (bits)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH18 : (Pre bits)) (PreH19 : (1 <= r)) (PreH20 : (r <= 447)) (PreH21 : ((r * r) = n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < r)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= r)) (PreH26 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH27 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((((r - 1) * r) + j) < (r * r))

noncomputable def solver_entail_wit_5_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = (r - 1))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (r - 1))) (PreH4 : (i ≠ (0 : Int))) (PreH5 : (j < r)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (bits)) = n)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH10 : (Pre bits)) (PreH11 : (1 <= r)) (PreH12 : (r <= 447)) (PreH13 : ((r * r) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < r)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= r)) (PreH18 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH19 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ ((0 : Int) <= ((i * r) + j)) ” &&
  “ (((i * r) + j) < n) ” &&
  “ (1 <= INT_MAX) ” &&
  “ (1 >= INT_MIN) ” &&
  “ (j = (r - 1)) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (r - 1)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (j < r) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (49))
  ** ((( &( "border" ) )) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (r <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (1 <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (r >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (1 >= INT_MIN)) (PreH11 : (j = (r - 1))) (PreH12 : (j ≠ (0 : Int))) (PreH13 : (i ≠ (r - 1))) (PreH14 : (i ≠ (0 : Int))) (PreH15 : (j < r)) (PreH16 : (2 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (((@Zlength Int) (bits)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH20 : (Pre bits)) (PreH21 : (1 <= r)) (PreH22 : (r <= 447)) (PreH23 : ((r * r) = n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i < r)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= r)) (PreH28 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH29 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ (((i * r) + (r - 1)) < (r * r)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (r <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (1 <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (r >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (1 >= INT_MIN)) (PreH11 : (j = (r - 1))) (PreH12 : (j ≠ (0 : Int))) (PreH13 : (i ≠ (r - 1))) (PreH14 : (i ≠ (0 : Int))) (PreH15 : (j < r)) (PreH16 : (2 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (((@Zlength Int) (bits)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH20 : (Pre bits)) (PreH21 : (1 <= r)) (PreH22 : (r <= 447)) (PreH23 : ((r * r) = n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i < r)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= r)) (PreH28 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH29 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (((i * r) + (r - 1)) < (r * r))

noncomputable def solver_entail_wit_5_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ (r - 1))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (r - 1))) (PreH4 : (i ≠ (0 : Int))) (PreH5 : (j < r)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (bits)) = n)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH10 : (Pre bits)) (PreH11 : (1 <= r)) (PreH12 : (r <= 447)) (PreH13 : ((r * r) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < r)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= r)) (PreH18 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH19 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  ((( &( "want" ) )) # Char |-> (48))
  ** ((( &( "border" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s n bits)
|--
  “ ((0 : Int) <= ((i * r) + j)) ” &&
  “ (((i * r) + j) < n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((0 : Int) >= INT_MIN) ” &&
  “ (j ≠ (r - 1)) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (r - 1)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (j < r) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "want" ) )) # Char |-> (48))
  ** ((( &( "border" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (r <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (r >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((0 : Int) >= INT_MIN)) (PreH11 : (j ≠ (r - 1))) (PreH12 : (j ≠ (0 : Int))) (PreH13 : (i ≠ (r - 1))) (PreH14 : (i ≠ (0 : Int))) (PreH15 : (j < r)) (PreH16 : (2 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (((@Zlength Int) (bits)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH20 : (Pre bits)) (PreH21 : (1 <= r)) (PreH22 : (r <= 447)) (PreH23 : ((r * r) = n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i < r)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= r)) (PreH28 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH29 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ (((i * r) + j) < (r * r)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (r <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (r >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((0 : Int) >= INT_MIN)) (PreH11 : (j ≠ (r - 1))) (PreH12 : (j ≠ (0 : Int))) (PreH13 : (i ≠ (r - 1))) (PreH14 : (i ≠ (0 : Int))) (PreH15 : (j < r)) (PreH16 : (2 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (((@Zlength Int) (bits)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH20 : (Pre bits)) (PreH21 : (1 <= r)) (PreH22 : (r <= 447)) (PreH23 : ((r * r) = n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i < r)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= r)) (PreH28 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH29 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (((i * r) + j) < (r * r))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : (1 <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < r)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= r)) (PreH14 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH15 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < (i + 1))) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : (1 <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < r)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= r)) (PreH14 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH15 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < (i + 1))) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : (1 <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < r)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= r)) (PreH14 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH15 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < (i + 1))) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))

noncomputable def solver_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < (j + 1))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < (j + 1))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  forall (y : Int), ((((0 : Int) <= y) ∧ (y < (j + 1))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))

noncomputable def solver_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (0 : Int))) (PreH7 : (j < r)) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (((@Zlength Int) (bits)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH12 : (Pre bits)) (PreH13 : (1 <= r)) (PreH14 : (r <= 447)) (PreH15 : ((r * r) = n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < r)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= r)) (PreH20 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH21 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < (j + 1))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (0 : Int))) (PreH7 : (j < r)) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (((@Zlength Int) (bits)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH12 : (Pre bits)) (PreH13 : (1 <= r)) (PreH14 : (r <= 447)) (PreH15 : ((r * r) = n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < r)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= r)) (PreH20 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH21 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < (j + 1))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (0 : Int))) (PreH7 : (j < r)) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (((@Zlength Int) (bits)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH12 : (Pre bits)) (PreH13 : (1 <= r)) (PreH14 : (r <= 447)) (PreH15 : ((r * r) = n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < r)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= r)) (PreH20 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH21 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  forall (y : Int), ((((0 : Int) <= y) ∧ (y < (j + 1))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))

noncomputable def solver_entail_wit_7_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (r - 1))) (PreH7 : (i ≠ (0 : Int))) (PreH8 : (j < r)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (((@Zlength Int) (bits)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH13 : (Pre bits)) (PreH14 : (1 <= r)) (PreH15 : (r <= 447)) (PreH16 : ((r * r) = n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < r)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= r)) (PreH21 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH22 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < (j + 1))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (r - 1))) (PreH7 : (i ≠ (0 : Int))) (PreH8 : (j < r)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (((@Zlength Int) (bits)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH13 : (Pre bits)) (PreH14 : (1 <= r)) (PreH15 : (r <= 447)) (PreH16 : ((r * r) = n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < r)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= r)) (PreH21 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH22 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < (j + 1))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (r - 1))) (PreH7 : (i ≠ (0 : Int))) (PreH8 : (j < r)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (((@Zlength Int) (bits)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH13 : (Pre bits)) (PreH14 : (1 <= r)) (PreH15 : (r <= 447)) (PreH16 : ((r * r) = n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < r)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= r)) (PreH21 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH22 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  forall (y : Int), ((((0 : Int) <= y) ∧ (y < (j + 1))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))

noncomputable def solver_entail_wit_7_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < (j + 1))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < (j + 1))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  forall (y : Int), ((((0 : Int) <= y) ∧ (y < (j + 1))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))

noncomputable def solver_entail_wit_7_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) = 48)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (j ≠ (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < (j + 1))) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  (charArray.full s n bits)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : (1 <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= r)) (PreH12 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ (Spec bits 1) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : (1 <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= r)) (PreH12 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ (Spec bits 1) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (bits)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH6 : (Pre bits)) (PreH7 : (1 <= r)) (PreH8 : (r <= 447)) (PreH9 : ((r * r) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= r)) (PreH12 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) ,
  (Spec bits 1)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ (Spec bits (0 : Int)) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ (Spec bits (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (Spec bits (0 : Int))

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (0 : Int))) (PreH7 : (j < r)) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (((@Zlength Int) (bits)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH12 : (Pre bits)) (PreH13 : (1 <= r)) (PreH14 : (r <= 447)) (PreH15 : ((r * r) = n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < r)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= r)) (PreH20 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH21 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ (Spec bits (0 : Int)) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (0 : Int))) (PreH7 : (j < r)) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (((@Zlength Int) (bits)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH12 : (Pre bits)) (PreH13 : (1 <= r)) (PreH14 : (r <= 447)) (PreH15 : ((r * r) = n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < r)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= r)) (PreH20 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH21 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ (Spec bits (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (0 : Int))) (PreH7 : (j < r)) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (((@Zlength Int) (bits)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH12 : (Pre bits)) (PreH13 : (1 <= r)) (PreH14 : (r <= 447)) (PreH15 : ((r * r) = n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < r)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= r)) (PreH20 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH21 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (Spec bits (0 : Int))

noncomputable def solver_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (r - 1))) (PreH7 : (i ≠ (0 : Int))) (PreH8 : (j < r)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (((@Zlength Int) (bits)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH13 : (Pre bits)) (PreH14 : (1 <= r)) (PreH15 : (r <= 447)) (PreH16 : ((r * r) = n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < r)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= r)) (PreH21 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH22 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ (Spec bits (0 : Int)) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (r - 1))) (PreH7 : (i ≠ (0 : Int))) (PreH8 : (j < r)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (((@Zlength Int) (bits)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH13 : (Pre bits)) (PreH14 : (1 <= r)) (PreH15 : (r <= 447)) (PreH16 : ((r * r) = n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < r)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= r)) (PreH21 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH22 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ (Spec bits (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (i = (r - 1))) (PreH7 : (i ≠ (0 : Int))) (PreH8 : (j < r)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (((@Zlength Int) (bits)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH13 : (Pre bits)) (PreH14 : (1 <= r)) (PreH15 : (r <= 447)) (PreH16 : ((r * r) = n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < r)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= r)) (PreH21 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH22 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (Spec bits (0 : Int))

noncomputable def solver_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ (Spec bits (0 : Int)) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ (Spec bits (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 49)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : (1 <= INT_MAX)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (j = (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (Spec bits (0 : Int))

noncomputable def solver_return_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 48)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (j ≠ (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ (Spec bits (0 : Int)) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 48)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (j ≠ (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  TT && emp 
|--
  “ (Spec bits (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((i * r) + j) bits (0 : Int)) ≠ 48)) (PreH2 : ((0 : Int) <= ((i * r) + j))) (PreH3 : (((i * r) + j) < n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (j ≠ (r - 1))) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (i ≠ (r - 1))) (PreH9 : (i ≠ (0 : Int))) (PreH10 : (j < r)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (bits)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH15 : (Pre bits)) (PreH16 : (1 <= r)) (PreH17 : (r <= 447)) (PreH18 : ((r * r) = n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < r)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= r)) (PreH23 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH24 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (Spec bits (0 : Int))

noncomputable def solver_return_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) ,
forall (PreH1 : ((r * r) ≠ n)) (PreH2 : (((r + 1) * (r + 1)) > n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (bits)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH7 : (Pre bits)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r <= 447)) (PreH10 : ((r * r) <= n)) ,
  (charArray.full s n bits)
|--
  “ (Spec bits (0 : Int)) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (r : Int) ,
forall (PreH1 : ((r * r) ≠ n)) (PreH2 : (((r + 1) * (r + 1)) > n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (bits)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH7 : (Pre bits)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r <= 447)) (PreH10 : ((r * r) <= n)) ,
  TT && emp 
|--
  “ (Spec bits (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (r : Int) ,
forall (PreH1 : ((r * r) ≠ n)) (PreH2 : (((r + 1) * (r + 1)) > n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (bits)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH7 : (Pre bits)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r <= 447)) (PreH10 : ((r * r) <= n)) ,
  (Spec bits (0 : Int))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : (1 <= INT_MAX)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (j = (0 : Int))) (PreH6 : (i ≠ (r - 1))) (PreH7 : (i ≠ (0 : Int))) (PreH8 : (j < r)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (((@Zlength Int) (bits)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH13 : (Pre bits)) (PreH14 : (1 <= r)) (PreH15 : (r <= 447)) (PreH16 : ((r * r) = n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < r)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= r)) (PreH21 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH22 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ ((0 : Int) <= ((i * r) + j)) ” &&
  “ (((i * r) + j) < n) ” &&
  “ (1 <= INT_MAX) ” &&
  “ (1 >= INT_MIN) ” &&
  “ (j = (0 : Int)) ” &&
  “ (i ≠ (r - 1)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (j < r) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  (((s + (((i * r) + j) * sizeof(CHAR)))) # Char |-> ((Znth ((i * r) + j) bits (0 : Int))))
  ** (charArray.missing_i s ((i * r) + j) (0 : Int) n bits)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : (1 <= INT_MAX)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (i = (0 : Int))) (PreH6 : (j < r)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (bits)) = n)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH11 : (Pre bits)) (PreH12 : (1 <= r)) (PreH13 : (r <= 447)) (PreH14 : ((r * r) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < r)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= r)) (PreH19 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH20 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ ((0 : Int) <= ((i * r) + j)) ” &&
  “ (((i * r) + j) < n) ” &&
  “ (1 <= INT_MAX) ” &&
  “ (1 >= INT_MIN) ” &&
  “ (i = (0 : Int)) ” &&
  “ (j < r) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  (((s + (((i * r) + j) * sizeof(CHAR)))) # Char |-> ((Znth ((i * r) + j) bits (0 : Int))))
  ** (charArray.missing_i s ((i * r) + j) (0 : Int) n bits)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : (1 <= INT_MAX)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (i = (r - 1))) (PreH6 : (i ≠ (0 : Int))) (PreH7 : (j < r)) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (((@Zlength Int) (bits)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH12 : (Pre bits)) (PreH13 : (1 <= r)) (PreH14 : (r <= 447)) (PreH15 : ((r * r) = n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < r)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= r)) (PreH20 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH21 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ ((0 : Int) <= ((i * r) + j)) ” &&
  “ (((i * r) + j) < n) ” &&
  “ (1 <= INT_MAX) ” &&
  “ (1 >= INT_MIN) ” &&
  “ (i = (r - 1)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (j < r) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  (((s + (((i * r) + j) * sizeof(CHAR)))) # Char |-> ((Znth ((i * r) + j) bits (0 : Int))))
  ** (charArray.missing_i s ((i * r) + j) (0 : Int) n bits)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : (1 <= INT_MAX)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (j = (r - 1))) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ ((0 : Int) <= ((i * r) + j)) ” &&
  “ (((i * r) + j) < n) ” &&
  “ (1 <= INT_MAX) ” &&
  “ (1 >= INT_MIN) ” &&
  “ (j = (r - 1)) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (r - 1)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (j < r) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  (((s + (((i * r) + j) * sizeof(CHAR)))) # Char |-> ((Znth ((i * r) + j) bits (0 : Int))))
  ** (charArray.missing_i s ((i * r) + j) (0 : Int) n bits)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (r : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * r) + j))) (PreH2 : (((i * r) + j) < n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (j ≠ (r - 1))) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (i ≠ (r - 1))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (j < r)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (bits)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49)))) (PreH14 : (Pre bits)) (PreH15 : (1 <= r)) (PreH16 : (r <= 447)) (PreH17 : ((r * r) = n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < r)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j <= r)) (PreH22 : forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48))))) (PreH23 : forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48))))) ,
  (charArray.full s n bits)
|--
  “ ((0 : Int) <= ((i * r) + j)) ” &&
  “ (((i * r) + j) < n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((0 : Int) >= INT_MIN) ” &&
  “ (j ≠ (r - 1)) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (r - 1)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (j < r) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (bits)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k bits (0 : Int)) = 48) ∨ ((Znth k bits (0 : Int)) = 49))) ” &&
  “ (Pre bits) ” &&
  “ (1 <= r) ” &&
  “ (r <= 447) ” &&
  “ ((r * r) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= r) ” &&
  “ forall (x : Int), forall (y : Int), ((((((0 : Int) <= x) ∧ (x < i)) ∧ ((0 : Int) <= y)) ∧ (y < r)) -> ((((((x = (0 : Int)) ∨ (x = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 49)) ∨ (((((x ≠ (0 : Int)) ∧ (x ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((x * r) + y) bits (0 : Int)) = 48)))) ” &&
  “ forall (y : Int), ((((0 : Int) <= y) ∧ (y < j)) -> ((((((i = (0 : Int)) ∨ (i = (r - 1))) ∨ (y = (0 : Int))) ∨ (y = (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 49)) ∨ (((((i ≠ (0 : Int)) ∧ (i ≠ (r - 1))) ∧ (y ≠ (0 : Int))) ∧ (y ≠ (r - 1))) ∧ ((Znth ((i * r) + y) bits (0 : Int)) = 48)))) ”
  &&  (((s + (((i * r) + j) * sizeof(CHAR)))) # Char |-> ((Znth ((i * r) + j) bits (0 : Int))))
  ** (charArray.missing_i s ((i * r) + j) (0 : Int) n bits)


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
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_5 : solver_entail_wit_7_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_3 : solver_entail_wit_5_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_4 : solver_entail_wit_5_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_5 : solver_entail_wit_5_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_3 : solver_entail_wit_7_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_4 : solver_entail_wit_7_4 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)
  proof_of_solver_return_wit_4 : solver_return_wit_4 (programVariables := programVariables)
  proof_of_solver_return_wit_5 : solver_return_wit_5 (programVariables := programVariables)
  proof_of_solver_return_wit_6 : solver_return_wit_6 (programVariables := programVariables)
  proof_of_solver_return_wit_7 : solver_return_wit_7 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P004_2008B_square_or_not_goal
