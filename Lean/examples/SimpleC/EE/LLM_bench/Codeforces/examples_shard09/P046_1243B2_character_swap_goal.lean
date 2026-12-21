import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P046_1243B2_character_swap_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) ,
forall (PreH1 : (Pre source target)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i source (0 : Int))) ∧ ((Znth i source (0 : Int)) <= 122)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i target (0 : Int))) ∧ ((Znth i target (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (target)) = n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ( &( "cnt" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (((Znth i source (0 : Int)) - 97) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i source (0 : Int)) - 97)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) ”
) ∨
(
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ ((INT_MIN) <= ((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (charArray.full t n target)
  ** (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (((Znth i target (0 : Int)) - 97) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i target (0 : Int)) - 97)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (charArray.full t n target)
  ** (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full t n target)
  ** (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (((Znth ((Znth i target (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Znth i target (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)) (0 : Int)) + 1)) ”
) ∨
(
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full t n target)
  ** (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (((Znth ((Znth i target (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Znth i target (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)) (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full t n target)
  ** (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (((Znth ((Znth i target (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)) (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full t n target)
  ** (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ ((INT_MIN) <= ((Znth ((Znth i target (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)) (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full t n target)
  ** (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i target (0 : Int)) - 97)) (((Znth ((Znth i target (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)) (0 : Int)) + 1)) (((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))))
  ** (charArray.full t n target)
  ** (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i target (0 : Int)) - 97)) (((Znth ((Znth i target (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)) (0 : Int)) + 1)) (((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))))
  ** (charArray.full t n target)
  ** (charArray.full s n source)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (Pre source target)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (target)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 26)) (PreH10 : (CountedPrefix source target n counts)) (PreH11 : (CountsEvenBefore counts c)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (26 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 26) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (c < 26)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts)) (PreH12 : (CountsEvenBefore counts c)) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (((Znth c counts (0 : Int)) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (c < 26)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts)) (PreH12 : (CountsEvenBefore counts c)) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (Pre source target)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (n = ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (target)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c < 26)) (PreH8 : (CountedPrefix source target n counts)) (PreH9 : (CombinedOddAt source target c)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (Pre source target)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (n = ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (target)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c < 26)) (PreH8 : (CountedPrefix source target n counts)) (PreH9 : (CombinedOddAt source target c)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (c < 26)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts)) (PreH12 : (CountsEvenBefore counts c)) (PreH13 : ((Z.rem (Znth c counts (0 : Int)) 2) = (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (c < 26)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts)) (PreH12 : (CountsEvenBefore counts c)) (PreH13 : ((Z.rem (Znth c counts (0 : Int)) 2) = (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) ,
forall (PreH1 : (Pre source target)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (target)) = n)) (PreH8 : (CountedPrefix source target n counts)) (PreH9 : (CombinedEven source target)) ,
  ((( &( "m" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) ,
forall (PreH1 : (Pre source target)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (target)) = n)) (PreH8 : (CountedPrefix source target n counts)) (PreH9 : (CombinedEven source target)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "m" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (m : Int) ,
forall (PreH1 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= (2 * i))) (PreH14 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH15 : (OperationLists ops is js)) (PreH16 : (RepairState source target ss tt i ops)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (charArray.full t n tt)
  ** (charArray.full s n ss)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (m : Int) ,
forall (PreH1 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= (2 * i))) (PreH14 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH15 : (OperationLists ops is js)) (PreH16 : (RepairState source target ss tt i ops)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (charArray.full t n tt)
  ** (charArray.full s n ss)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : ((Znth j ss (0 : Int)) ≠ (Znth i ss (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= (2 * i))) (PreH18 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH19 : (OperationLists ops is js)) (PreH20 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : ((Znth j ss (0 : Int)) ≠ (Znth i ss (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= (2 * i))) (PreH18 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH19 : (OperationLists ops is js)) (PreH20 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= (2 * i))) (PreH18 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH19 : (OperationLists ops is js)) (PreH20 : (RepairState source target ss tt i ops)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ss (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ss (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ss (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ss (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (intArray.full oj (m + 1) (js ++ ((i + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ss (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((m + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (m + 1)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (intArray.full oj (m + 1) (js ++ ((i + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ss (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= (2 * i))) (PreH18 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH19 : (OperationLists ops is js)) (PreH20 : (RepairState source target ss tt i ops)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= (2 * i))) (PreH18 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH19 : (OperationLists ops is js)) (PreH20 : (RepairState source target ss tt i ops)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : ((Znth j tt (0 : Int)) ≠ (Znth i ss (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH16 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : ((Znth j tt (0 : Int)) ≠ (Znth i ss (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH16 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH16 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH16 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH16 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ss (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ss (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ss (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ss (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ss (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((m + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (m + 1)) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ss (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (intArray.full oi ((m + 1) + 1) ((is ++ ((j + 1) :: (@List.nil Int))) ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi ((m + 1) + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (intArray.full oi ((m + 1) + 1) ((is ++ ((j + 1) :: (@List.nil Int))) ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi ((m + 1) + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (intArray.full oj ((m + 1) + 1) ((js ++ ((j + 1) :: (@List.nil Int))) ++ ((i + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj ((m + 1) + 1) (2 * n))
  ** (intArray.full oi ((m + 1) + 1) ((is ++ ((j + 1) :: (@List.nil Int))) ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi ((m + 1) + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (((m + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((m + 1) + 1)) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (intArray.full oj ((m + 1) + 1) ((js ++ ((j + 1) :: (@List.nil Int))) ++ ((i + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj ((m + 1) + 1) (2 * n))
  ** (intArray.full oi ((m + 1) + 1) ((is ++ ((j + 1) :: (@List.nil Int))) ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi ((m + 1) + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (intArray.full oj ((m + 1) + 1) ((js ++ ((j + 1) :: (@List.nil Int))) ++ ((i + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj ((m + 1) + 1) (2 * n))
  ** (intArray.full oi ((m + 1) + 1) ((is ++ ((j + 1) :: (@List.nil Int))) ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi ((m + 1) + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (((m + 1) + 1)))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (intArray.full oj ((m + 1) + 1) ((js ++ ((j + 1) :: (@List.nil Int))) ++ ((i + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj ((m + 1) + 1) (2 * n))
  ** (intArray.full oi ((m + 1) + 1) ((is ++ ((j + 1) :: (@List.nil Int))) ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi ((m + 1) + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (((m + 1) + 1)))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (m : Int) ,
forall (PreH1 : ((Znth i ss (0 : Int)) = (Znth i tt (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= (2 * i))) (PreH14 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH15 : (OperationLists ops is js)) (PreH16 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n tt)
  ** (charArray.full s n ss)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (m : Int) ,
forall (PreH1 : ((Znth i ss (0 : Int)) = (Znth i tt (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= (2 * i))) (PreH14 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH15 : (OperationLists ops is js)) (PreH16 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n tt)
  ** (charArray.full s n ss)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (intArray.full oj (m + 1) (js ++ ((i + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (intArray.full oj (m + 1) (js ++ ((i + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "oi" ) )) # Ptr |-> (oi))
  ** ((( &( "oj" ) )) # Ptr |-> (oj))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) ,
forall (PreH1 : (Pre source target)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i source (0 : Int))) ∧ ((Znth i source (0 : Int)) <= 122)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i target (0 : Int))) ∧ ((Znth i target (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (target)) = n)) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  EX counts : (List Int),
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (CountedPrefix source target (0 : Int) counts) ”
  &&  (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) ,
forall (PreH1 : (Pre source target)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i source (0 : Int))) ∧ ((Znth i source (0 : Int)) <= 122)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i target (0 : Int))) ∧ ((Znth i target (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (target)) = n)) ,
  TT && emp 
|--
  “ (CountedPrefix source target (0 : Int) ((@repeat_Z Int) ((0 : Int)) (26))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (n : Int) ,
forall (PreH1 : (Pre source target)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i source (0 : Int))) ∧ ((Znth i source (0 : Int)) <= 122)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i target (0 : Int))) ∧ ((Znth i target (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (target)) = n)) ,
  (CountedPrefix source target (0 : Int) ((@repeat_Z Int) ((0 : Int)) (26)))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i target (0 : Int)) - 97)) (((Znth ((Znth i target (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)) (0 : Int)) + 1)) (((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))))
  ** (charArray.full t n target)
  ** (charArray.full s n source)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  EX counts_2 : (List Int),
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (CountedPrefix source target (i + 1) counts_2) ”
  &&  (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  TT && emp 
|--
  “ (CountedPrefix source target (i + 1) ((@replace_Znth Int) (((Znth i target (0 : Int)) - 97)) (((Znth ((Znth i target (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)) (0 : Int)) + 1)) (((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (n : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (CountedPrefix source target (i + 1) ((@replace_Znth Int) (((Znth i target (0 : Int)) - 97)) (((Znth ((Znth i target (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)) (0 : Int)) + 1)) (((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 26) ” &&
  “ (CountedPrefix source target n counts_2) ” &&
  “ (CountsEvenBefore counts_2 (0 : Int)) ”
  &&  (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  TT && emp 
|--
  “ (CountsEvenBefore counts (0 : Int)) ” &&
  “ (CountedPrefix source target n counts) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (n : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (CountsEvenBefore counts (0 : Int))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (n : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (CountedPrefix source target n counts)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (c < 26)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts)) (PreH12 : (CountsEvenBefore counts c)) (PreH13 : ((Z.rem (Znth c counts (0 : Int)) 2) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  EX counts_2 : (List Int),
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 26) ” &&
  “ (CountedPrefix source target n counts_2) ” &&
  “ (CombinedOddAt source target c) ”
  &&  (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (c < 26)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts)) (PreH12 : (CountsEvenBefore counts c)) (PreH13 : ((Z.rem (Znth c counts (0 : Int)) 2) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (CombinedOddAt source target c) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (n : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (c < 26)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts)) (PreH12 : (CountsEvenBefore counts c)) (PreH13 : ((Z.rem (Znth c counts (0 : Int)) 2) ≠ (0 : Int))) ,
  (CombinedOddAt source target c)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (c >= 26)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts)) (PreH12 : (CountsEvenBefore counts c)) ,
  (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ (CountedPrefix source target n counts_2) ” &&
  “ (CombinedEven source target) ”
  &&  (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (c >= 26)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts)) (PreH12 : (CountsEvenBefore counts c)) ,
  TT && emp 
|--
  “ (CombinedEven source target) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (n : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (c >= 26)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts)) (PreH12 : (CountsEvenBefore counts c)) ,
  (CombinedEven source target)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (c < 26)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts)) (PreH12 : (CountsEvenBefore counts c)) (PreH13 : ((Z.rem (Znth c counts (0 : Int)) 2) = (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  EX counts_2 : (List Int),
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= 26) ” &&
  “ (CountedPrefix source target n counts_2) ” &&
  “ (CountsEvenBefore counts_2 (c + 1)) ”
  &&  (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (c < 26)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts)) (PreH12 : (CountsEvenBefore counts c)) (PreH13 : ((Z.rem (Znth c counts (0 : Int)) 2) = (0 : Int))) ,
  TT && emp 
|--
  “ (CountsEvenBefore counts (c + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (n : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (c < 26)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts)) (PreH12 : (CountsEvenBefore counts c)) (PreH13 : ((Z.rem (Znth c counts (0 : Int)) 2) = (0 : Int))) ,
  (CountsEvenBefore counts (c + 1))

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) ,
forall (PreH1 : (Pre source target)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (target)) = n)) (PreH8 : (CountedPrefix source target n counts)) (PreH9 : (CombinedEven source target)) ,
  (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX ss : (List Int), EX tt : (List Int), EX ops : (List (Int × Int)), EX is : (List Int), EX js : (List Int), EX counts_2 : (List Int),
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (2 * (0 : Int))) ” &&
  “ ((0 : Int) = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt (0 : Int) ops) ”
  &&  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi (0 : Int) is)
  ** (intArray.undef_seg oi (0 : Int) (2 * n))
  ** (intArray.full oj (0 : Int) js)
  ** (intArray.undef_seg oj (0 : Int) (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (counts : (List Int)) ,
forall (PreH1 : (Pre source target)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (target)) = n)) (PreH8 : (CountedPrefix source target n counts)) (PreH9 : (CombinedEven source target)) ,
  TT && emp 
|--
  EX ops : (List (Int × Int)),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (source))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (2 * (0 : Int))) ” &&
  “ ((0 : Int) = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops (@List.nil Int) (@List.nil Int)) ” &&
  “ (RepairState source target source target (0 : Int) ops) ”
  &&  emp
)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (m : Int) ,
forall (PreH1 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= (2 * i))) (PreH14 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH15 : (OperationLists ops is js)) (PreH16 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n tt)
  ** (charArray.full s n ss)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX ss_2 : (List Int), EX tt_2 : (List Int), EX ops_2 : (List (Int × Int)), EX is_2 : (List Int), EX js_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss_2 (0 : Int))) ∧ ((Znth k ss_2 (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt_2 (0 : Int))) ∧ ((Znth k tt_2 (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((Znth i ss_2 (0 : Int)) ≠ (Znth i tt_2 (0 : Int))) ” &&
  “ (NoValueInRange ss_2 (Znth i ss_2 (0 : Int)) (i + 1) (i + 1)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (OperationLists ops_2 is_2 js_2) ” &&
  “ (RepairState source target ss_2 tt_2 i ops_2) ”
  &&  (charArray.full s n ss_2)
  ** (charArray.full t n tt_2)
  ** (intArray.full oi m is_2)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js_2)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (m : Int) ,
forall (PreH1 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= (2 * i))) (PreH14 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH15 : (OperationLists ops is js)) (PreH16 : (RepairState source target ss tt i ops)) ,
  TT && emp 
|--
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (n : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (m : Int) ,
forall (PreH1 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= (2 * i))) (PreH14 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH15 : (OperationLists ops is js)) (PreH16 : (RepairState source target ss tt i ops)) ,
  (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) (i + 1))

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : ((Znth j ss (0 : Int)) ≠ (Znth i ss (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= (2 * i))) (PreH18 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH19 : (OperationLists ops is js)) (PreH20 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX ss_2 : (List Int), EX tt_2 : (List Int), EX ops_2 : (List (Int × Int)), EX is_2 : (List Int), EX js_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss_2 (0 : Int))) ∧ ((Znth k ss_2 (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt_2 (0 : Int))) ∧ ((Znth k tt_2 (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((Znth i ss_2 (0 : Int)) ≠ (Znth i tt_2 (0 : Int))) ” &&
  “ (NoValueInRange ss_2 (Znth i ss_2 (0 : Int)) (i + 1) (j + 1)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (OperationLists ops_2 is_2 js_2) ” &&
  “ (RepairState source target ss_2 tt_2 i ops_2) ”
  &&  (charArray.full s n ss_2)
  ** (charArray.full t n tt_2)
  ** (intArray.full oi m is_2)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js_2)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : ((Znth j ss (0 : Int)) ≠ (Znth i ss (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= (2 * i))) (PreH18 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH19 : (OperationLists ops is js)) (PreH20 : (RepairState source target ss tt i ops)) ,
  TT && emp 
|--
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) (j + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (n : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : ((Znth j ss (0 : Int)) ≠ (Znth i ss (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= (2 * i))) (PreH18 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH19 : (OperationLists ops is js)) (PreH20 : (RepairState source target ss tt i ops)) ,
  (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) (j + 1))

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= (2 * i))) (PreH18 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH19 : (OperationLists ops is js)) (PreH20 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX ss_2 : (List Int), EX tt_2 : (List Int), EX ops_2 : (List (Int × Int)), EX is_2 : (List Int), EX js_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss_2 (0 : Int))) ∧ ((Znth k ss_2 (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt_2 (0 : Int))) ∧ ((Znth k tt_2 (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((Znth i ss_2 (0 : Int)) ≠ (Znth i tt_2 (0 : Int))) ” &&
  “ (NoValueInRange ss_2 (Znth i ss_2 (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt_2 (Znth i ss_2 (0 : Int)) (i + 1) (i + 1)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (OperationLists ops_2 is_2 js_2) ” &&
  “ (RepairState source target ss_2 tt_2 i ops_2) ”
  &&  (charArray.full s n ss_2)
  ** (charArray.full t n tt_2)
  ** (intArray.full oi m is_2)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js_2)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= (2 * i))) (PreH18 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH19 : (OperationLists ops is js)) (PreH20 : (RepairState source target ss tt i ops)) ,
  TT && emp 
|--
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) (i + 1)) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (n : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= (2 * i))) (PreH18 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH19 : (OperationLists ops is js)) (PreH20 : (RepairState source target ss tt i ops)) ,
  (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) (i + 1))

noncomputable def solver_entail_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (n : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= (2 * i))) (PreH18 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH19 : (OperationLists ops is js)) (PreH20 : (RepairState source target ss tt i ops)) ,
  (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)

noncomputable def solver_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : ((Znth j tt (0 : Int)) ≠ (Znth i ss (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH16 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX ss_2 : (List Int), EX tt_2 : (List Int), EX ops_2 : (List (Int × Int)), EX is_2 : (List Int), EX js_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss_2 (0 : Int))) ∧ ((Znth k ss_2 (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt_2 (0 : Int))) ∧ ((Znth k tt_2 (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((Znth i ss_2 (0 : Int)) ≠ (Znth i tt_2 (0 : Int))) ” &&
  “ (NoValueInRange ss_2 (Znth i ss_2 (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt_2 (Znth i ss_2 (0 : Int)) (i + 1) (j + 1)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (OperationLists ops_2 is_2 js_2) ” &&
  “ (RepairState source target ss_2 tt_2 i ops_2) ”
  &&  (charArray.full s n ss_2)
  ** (charArray.full t n tt_2)
  ** (intArray.full oi m is_2)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js_2)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : ((Znth j tt (0 : Int)) ≠ (Znth i ss (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH16 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  TT && emp 
|--
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) (j + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (n : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : ((Znth j tt (0 : Int)) ≠ (Znth i ss (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH16 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) (j + 1))

noncomputable def solver_entail_wit_12_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (intArray.full oj ((m + 1) + 1) ((js ++ ((j + 1) :: (@List.nil Int))) ++ ((i + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj ((m + 1) + 1) (2 * n))
  ** (intArray.full oi ((m + 1) + 1) ((is ++ ((j + 1) :: (@List.nil Int))) ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi ((m + 1) + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX ss_2 : (List Int), EX tt_2 : (List Int), EX ops_2 : (List (Int × Int)), EX is_2 : (List Int), EX js_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss_2 (0 : Int))) ∧ ((Znth k ss_2 (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt_2 (0 : Int))) ∧ ((Znth k tt_2 (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ((m + 1) + 1)) ” &&
  “ (((m + 1) + 1) <= (2 * (i + 1))) ” &&
  “ (((m + 1) + 1) = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (OperationLists ops_2 is_2 js_2) ” &&
  “ (RepairState source target ss_2 tt_2 (i + 1) ops_2) ”
  &&  (charArray.full s n ss_2)
  ** (charArray.full t n tt_2)
  ** (intArray.full oi ((m + 1) + 1) is_2)
  ** (intArray.undef_seg oi ((m + 1) + 1) (2 * n))
  ** (intArray.full oj ((m + 1) + 1) js_2)
  ** (intArray.undef_seg oj ((m + 1) + 1) (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  TT && emp 
|--
  EX ops_2 : (List (Int × Int)),
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))) (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))) (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (source))) ” &&
  “ ((0 : Int) <= ((((@Zlength (Int × Int)) (ops)) + 1) + 1)) ” &&
  “ (((((@Zlength (Int × Int)) (ops)) + 1) + 1) <= (2 * (i + 1))) ” &&
  “ (((((@Zlength (Int × Int)) (ops)) + 1) + 1) = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (OperationLists ops_2 ((is ++ ((j + 1) :: (@List.nil Int))) ++ ((j + 1) :: (@List.nil Int))) ((js ++ ((j + 1) :: (@List.nil Int))) ++ ((i + 1) :: (@List.nil Int)))) ” &&
  “ (RepairState source target ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))) ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))) (i + 1) ops_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (m : Int) ,
forall (PreH1 : ((Znth i ss (0 : Int)) = (Znth i tt (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= (2 * i))) (PreH14 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH15 : (OperationLists ops is js)) (PreH16 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n tt)
  ** (charArray.full s n ss)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX ss_2 : (List Int), EX tt_2 : (List Int), EX ops_2 : (List (Int × Int)), EX is_2 : (List Int), EX js_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss_2 (0 : Int))) ∧ ((Znth k ss_2 (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt_2 (0 : Int))) ∧ ((Znth k tt_2 (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * (i + 1))) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (OperationLists ops_2 is_2 js_2) ” &&
  “ (RepairState source target ss_2 tt_2 (i + 1) ops_2) ”
  &&  (charArray.full s n ss_2)
  ** (charArray.full t n tt_2)
  ** (intArray.full oi m is_2)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js_2)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (m : Int) ,
forall (PreH1 : ((Znth i ss (0 : Int)) = (Znth i tt (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= (2 * i))) (PreH14 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH15 : (OperationLists ops is js)) (PreH16 : (RepairState source target ss tt i ops)) ,
  TT && emp 
|--
  “ (RepairState source target ss tt (i + 1) ops) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (n : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (m : Int) ,
forall (PreH1 : ((Znth i ss (0 : Int)) = (Znth i tt (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= (2 * i))) (PreH14 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH15 : (OperationLists ops is js)) (PreH16 : (RepairState source target ss tt i ops)) ,
  (RepairState source target ss tt (i + 1) ops)

noncomputable def solver_entail_wit_12_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (intArray.full oj (m + 1) (js ++ ((i + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX ss_2 : (List Int), EX tt_2 : (List Int), EX ops_2 : (List (Int × Int)), EX is_2 : (List Int), EX js_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss_2 (0 : Int))) ∧ ((Znth k ss_2 (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt_2 (0 : Int))) ∧ ((Znth k tt_2 (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ ((m + 1) <= (2 * (i + 1))) ” &&
  “ ((m + 1) = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (OperationLists ops_2 is_2 js_2) ” &&
  “ (RepairState source target ss_2 tt_2 (i + 1) ops_2) ”
  &&  (charArray.full s n ss_2)
  ** (charArray.full t n tt_2)
  ** (intArray.full oi (m + 1) is_2)
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (intArray.full oj (m + 1) js_2)
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  TT && emp 
|--
  EX ops_2 : (List (Int × Int)),
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)) (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)) (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (source))) ” &&
  “ ((0 : Int) <= (((@Zlength (Int × Int)) (ops)) + 1)) ” &&
  “ ((((@Zlength (Int × Int)) (ops)) + 1) <= (2 * (i + 1))) ” &&
  “ ((((@Zlength (Int × Int)) (ops)) + 1) = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (OperationLists ops_2 (is ++ ((j + 1) :: (@List.nil Int))) (js ++ ((i + 1) :: (@List.nil Int)))) ” &&
  “ (RepairState source target ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)) ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)) (i + 1) ops_2) ”
  &&  emp
)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (m : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= m)) (PreH12 : (m <= (2 * i))) (PreH13 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH14 : (OperationLists ops is js)) (PreH15 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
|--
  EX out : (Option (List (Int × Int))), EX ops_2 : (List (Int × Int)), EX is_2 : (List Int), EX js_2 : (List Int),
  “ (Spec source target out) ” &&
  “ (out = ((@Option.some (List (Int × Int))) (ops_2))) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (((@Zlength (Int × Int)) (ops_2)) <= (2 * n)) ” &&
  “ (((@Zlength Int) (is_2)) = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (((@Zlength Int) (js_2)) = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength (Int × Int)) (ops_2)))) -> (((Znth q is_2 (0 : Int)) = (((@Prod.fst Int Int) ((Znth q ops_2 __default))) + 1)) ∧ ((Znth q js_2 (0 : Int)) = (((@Prod.snd Int Int) ((Znth q ops_2 __default))) + 1)))) ”
  &&  (charArray.full_shape s n)
  ** (charArray.full_shape t n)
  ** (intArray.full oi ((@Zlength (Int × Int)) (ops_2)) is_2)
  ** (intArray.undef_seg oi ((@Zlength (Int × Int)) (ops_2)) (2 * n))
  ** (intArray.full oj ((@Zlength (Int × Int)) (ops_2)) js_2)
  ** (intArray.undef_seg oj ((@Zlength (Int × Int)) (ops_2)) (2 * n))
) ∨
(
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (m : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= m)) (PreH12 : (m <= (2 * i))) (PreH13 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH14 : (OperationLists ops is js)) (PreH15 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
|--
  EX ops_2 : (List (Int × Int)), EX is_2 : (List Int), EX js_2 : (List Int),
  “ (Spec source target ((@Option.some (List (Int × Int))) (ops_2))) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (((@Zlength (Int × Int)) (ops_2)) <= (2 * n)) ” &&
  “ (((@Zlength Int) (is_2)) = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ (((@Zlength Int) (js_2)) = ((@Zlength (Int × Int)) (ops_2))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength (Int × Int)) (ops_2)))) -> (((Znth q is_2 (0 : Int)) = (((@Prod.fst Int Int) ((Znth q ops_2 __default))) + 1)) ∧ ((Znth q js_2 (0 : Int)) = (((@Prod.snd Int Int) ((Znth q ops_2 __default))) + 1)))) ”
  &&  (charArray.full_shape s n)
  ** (charArray.full_shape t n)
  ** (intArray.full oi ((@Zlength (Int × Int)) (ops_2)) is_2)
  ** (intArray.undef_seg oi ((@Zlength (Int × Int)) (ops_2)) (2 * n))
  ** (intArray.full oj ((@Zlength (Int × Int)) (ops_2)) js_2)
  ** (intArray.undef_seg oj ((@Zlength (Int × Int)) (ops_2)) (2 * n))
)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH16 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
|--
  EX out : (Option (List (Int × Int))), EX oi_cells : (List (Option Int)), EX oj_cells : (List (Option Int)),
  “ (Spec source target out) ” &&
  “ (out = (@Option.none (List (Int × Int)))) ” &&
  “ ((-1) = (-1)) ”
  &&  (charArray.full_shape s n)
  ** (charArray.full_shape t n)
  ** (intArray.mixed_full oi (2 * n) oi_cells)
  ** (intArray.mixed_full oj (2 * n) oj_cells)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target)) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH8 : (n = ((@Zlength Int) (source)))) (PreH9 : (((@Zlength Int) (target)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH15 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH16 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
|--
  EX oi_cells : (List (Option Int)), EX oj_cells : (List (Option Int)),
  “ (Spec source target (@Option.none (List (Int × Int)))) ”
  &&  (charArray.full_shape s n)
  ** (charArray.full_shape t n)
  ** (intArray.mixed_full oi (2 * n) oi_cells)
  ** (intArray.mixed_full oj (2 * n) oj_cells)
)

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (Pre source target)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (n = ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (target)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c < 26)) (PreH8 : (CountedPrefix source target n counts)) (PreH9 : (CombinedOddAt source target c)) ,
  (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  EX out : (Option (List (Int × Int))), EX oi_cells : (List (Option Int)), EX oj_cells : (List (Option Int)),
  “ (Spec source target out) ” &&
  “ (out = (@Option.none (List (Int × Int)))) ” &&
  “ ((-1) = (-1)) ”
  &&  (charArray.full_shape s n)
  ** (charArray.full_shape t n)
  ** (intArray.mixed_full oi (2 * n) oi_cells)
  ** (intArray.mixed_full oj (2 * n) oj_cells)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (Pre source target)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (n = ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (target)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c < 26)) (PreH8 : (CountedPrefix source target n counts)) (PreH9 : (CombinedOddAt source target c)) ,
  (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  EX oi_cells : (List (Option Int)), EX oj_cells : (List (Option Int)),
  “ (Spec source target (@Option.none (List (Int × Int)))) ”
  &&  (charArray.full_shape s n)
  ** (charArray.full_shape t n)
  ** (intArray.mixed_full oi (2 * n) oi_cells)
  ** (intArray.mixed_full oj (2 * n) oj_cells)
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (i < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (CountedPrefix source target i counts) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i source (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (i < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (CountedPrefix source target i counts) ”
  &&  (((( &( "cnt" ) ) + (((Znth i source (0 : Int)) - 97) * sizeof(INT)))) # Int |-> ((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int))))
  ** (intArray.missing_i ( &( "cnt" ) ) ((Znth i source (0 : Int)) - 97) (0 : Int) 26 counts)
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (i < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (CountedPrefix source target i counts) ”
  &&  (((( &( "cnt" ) ) + (((Znth i source (0 : Int)) - 97) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "cnt" ) ) ((Znth i source (0 : Int)) - 97) (0 : Int) 26 counts)
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (i < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (CountedPrefix source target i counts) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char |-> ((Znth i target (0 : Int))))
  ** (charArray.missing_i t i (0 : Int) n target)
  ** (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full s n source)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (charArray.full t n target)
  ** (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full s n source)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (i < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (CountedPrefix source target i counts) ”
  &&  (((( &( "cnt" ) ) + (((Znth i target (0 : Int)) - 97) * sizeof(INT)))) # Int |-> ((Znth ((Znth i target (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)) (0 : Int))))
  ** (intArray.missing_i ( &( "cnt" ) ) ((Znth i target (0 : Int)) - 97) (0 : Int) 26 ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full t n target)
  ** (charArray.full s n source)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts)) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full t n target)
  ** (charArray.full s n source)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
|--
  “ (i < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (CountedPrefix source target i counts) ”
  &&  (((( &( "cnt" ) ) + (((Znth i target (0 : Int)) - 97) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "cnt" ) ) ((Znth i target (0 : Int)) - 97) (0 : Int) 26 ((@replace_Znth Int) (((Znth i source (0 : Int)) - 97)) (((Znth ((Znth i source (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full t n target)
  ** (charArray.full s n source)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (counts : (List Int)) (c : Int) ,
forall (PreH1 : (c < 26)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts)) (PreH12 : (CountsEvenBefore counts c)) ,
  (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (c < 26) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 26) ” &&
  “ (CountedPrefix source target n counts) ” &&
  “ (CountsEvenBefore counts c) ”
  &&  (((( &( "cnt" ) ) + (c * sizeof(INT)))) # Int |-> ((Znth c counts (0 : Int))))
  ** (intArray.missing_i ( &( "cnt" ) ) c (0 : Int) 26 counts)
  ** (charArray.full s n source)
  ** (charArray.full t n target)
  ** (intArray.undef_full oi (2 * n))
  ** (intArray.undef_full oj (2 * n))

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (m : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= m)) (PreH12 : (m <= (2 * i))) (PreH13 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH14 : (OperationLists ops is js)) (PreH15 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (i < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i ss (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (m : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= m)) (PreH12 : (m <= (2 * i))) (PreH13 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH14 : (OperationLists ops is js)) (PreH15 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (i < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char |-> ((Znth i tt (0 : Int))))
  ** (charArray.missing_i t i (0 : Int) n tt)
  ** (charArray.full s n ss)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH14 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH15 : ((0 : Int) <= m)) (PreH16 : (m <= (2 * i))) (PreH17 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH18 : (OperationLists ops is js)) (PreH19 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char |-> ((Znth j ss (0 : Int))))
  ** (charArray.missing_i s j (0 : Int) n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH14 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH15 : ((0 : Int) <= m)) (PreH16 : (m <= (2 * i))) (PreH17 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH18 : (OperationLists ops is js)) (PreH19 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i ss (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char |-> ((Znth j ss (0 : Int))))
  ** (charArray.missing_i s j (0 : Int) n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char |-> ((Znth i tt (0 : Int))))
  ** (charArray.missing_i t i (0 : Int) n tt)
  ** (charArray.full s n ss)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n tt)
  ** (charArray.full s n ss)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i s j (0 : Int) n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i t i (0 : Int) n tt)
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((oi + (m * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** (intArray.full oi m is)
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= (2 * i))) (PreH19 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH20 : (OperationLists ops is js)) (PreH21 : (RepairState source target ss tt i ops)) ,
  (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j ss (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((oj + (m * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i tt (0 : Int))) (ss)))
  ** (intArray.full oj m js)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH14 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH15 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= (2 * i))) (PreH18 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH19 : (OperationLists ops is js)) (PreH20 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char |-> ((Znth j tt (0 : Int))))
  ** (charArray.missing_i t j (0 : Int) n tt)
  ** (charArray.full s n ss)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (Pre source target)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (source)))) (PreH8 : (((@Zlength Int) (target)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH14 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH15 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= (2 * i))) (PreH18 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH19 : (OperationLists ops is js)) (PreH20 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n tt)
  ** (charArray.full s n ss)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i ss (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char |-> ((Znth j ss (0 : Int))))
  ** (charArray.missing_i s j (0 : Int) n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char |-> ((Znth j tt (0 : Int))))
  ** (charArray.missing_i t j (0 : Int) n tt)
  ** (charArray.full s n ss)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n tt)
  ** (charArray.full s n ss)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i s j (0 : Int) n ss)
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** (charArray.full t n tt)
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i t j (0 : Int) n tt)
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** (intArray.full oi m is)
  ** (intArray.undef_seg oi m (2 * n))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((oi + (m * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** (intArray.full oi m is)
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** (intArray.full oj m js)
  ** (intArray.undef_seg oj m (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((oj + (m * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** (intArray.full oj m js)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char |-> ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))))
  ** (charArray.missing_i s j (0 : Int) n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))))
  ** (charArray.missing_i t i (0 : Int) n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i s j (0 : Int) n ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))
  ** (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** (charArray.full t n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i t i (0 : Int) n ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi (m + 1) (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((oi + ((m + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg oi ((m + 1) + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full oi (m + 1) (is ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (oi : Int) (oj : Int) (ss : (List Int)) (tt : (List Int)) (ops : (List (Int × Int))) (is : (List Int)) (js : (List Int)) (counts : (List Int)) (i : Int) (j : Int) (m : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (Pre source target)) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122)))) (PreH9 : (n = ((@Zlength Int) (source)))) (PreH10 : (((@Zlength Int) (target)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int)))) (PreH16 : (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n)) (PreH17 : (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= (2 * i))) (PreH20 : (m = ((@Zlength (Int × Int)) (ops)))) (PreH21 : (OperationLists ops is js)) (PreH22 : (RepairState source target ss tt i ops)) ,
  (intArray.full oi ((m + 1) + 1) ((is ++ ((j + 1) :: (@List.nil Int))) ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi ((m + 1) + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oj (m + 1) (2 * n))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (j < n) ” &&
  “ ((Znth j tt (0 : Int)) = (Znth i ss (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (Pre source target) ” &&
  “ (2 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k ss (0 : Int))) ∧ ((Znth k ss (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k tt (0 : Int))) ∧ ((Znth k tt (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (target)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((Znth i ss (0 : Int)) ≠ (Znth i tt (0 : Int))) ” &&
  “ (NoValueInRange ss (Znth i ss (0 : Int)) (i + 1) n) ” &&
  “ (NoValueInRange tt (Znth i ss (0 : Int)) (i + 1) j) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= (2 * i)) ” &&
  “ (m = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (OperationLists ops is js) ” &&
  “ (RepairState source target ss tt i ops) ”
  &&  (((oj + ((m + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg oj ((m + 1) + 1) (2 * n))
  ** (intArray.full oi ((m + 1) + 1) ((is ++ ((j + 1) :: (@List.nil Int))) ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg oi ((m + 1) + 1) (2 * n))
  ** (charArray.full t n ((@replace_Znth Int) (i) ((Znth j ((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)))))
  ** (charArray.full s n ((@replace_Znth Int) (j) ((Znth i ((@replace_Znth Int) (j) ((Znth j ss (0 : Int))) (tt)) (0 : Int))) (((@replace_Znth Int) (j) ((Znth j tt (0 : Int))) (ss)))))
  ** (intArray.full oj (m + 1) (js ++ ((j + 1) :: (@List.nil Int))))
  ** (intArray.full ( &( "cnt" ) ) 26 counts)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_52 : solver_safety_wit_52 (programVariables := programVariables)
  proof_of_solver_safety_wit_53 : solver_safety_wit_53 (programVariables := programVariables)
  proof_of_solver_safety_wit_54 : solver_safety_wit_54 (programVariables := programVariables)
  proof_of_solver_safety_wit_55 : solver_safety_wit_55 (programVariables := programVariables)
  proof_of_solver_safety_wit_56 : solver_safety_wit_56 (programVariables := programVariables)
  proof_of_solver_safety_wit_57 : solver_safety_wit_57 (programVariables := programVariables)
  proof_of_solver_safety_wit_58 : solver_safety_wit_58 (programVariables := programVariables)
  proof_of_solver_safety_wit_59 : solver_safety_wit_59 (programVariables := programVariables)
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
  proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_27 : solver_partial_solve_wit_27 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_28 : solver_partial_solve_wit_28 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_29 : solver_partial_solve_wit_29 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_30 : solver_partial_solve_wit_30 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_31 : solver_partial_solve_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_11 : solver_entail_wit_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_3 : solver_entail_wit_12_3 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_goal
