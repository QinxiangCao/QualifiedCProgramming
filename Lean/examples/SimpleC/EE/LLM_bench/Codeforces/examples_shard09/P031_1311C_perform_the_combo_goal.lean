import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P031_1311C_perform_the_combo_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def memset_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst : Int) (c : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (c = (0 : Int))) (PreH3 : (aligned_4 dst)) ,
  ((( &( "i" ) )) # UInt |->_)
  ** ((( &( "p" ) )) # Ptr |-> (dst))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # UInt |-> (n))
  ** (ucharArray.undef_full dst n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memset_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (c = (0 : Int))) (PreH4 : (aligned_4 dst)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) ,
  (ucharArray.full dst (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ (c :: (@List.nil Int))))
  ** (ucharArray.undef_seg dst (i + 1) n)
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # UInt |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (dst))
  ** ((( &( "i" ) )) # UInt |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def memset_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst : Int) (c : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (c = (0 : Int))) (PreH3 : (aligned_4 dst)) ,
  (ucharArray.undef_full dst n)
|--
  “ ((0 : Int) <= n) ” &&
  “ (c = (0 : Int)) ” &&
  “ (aligned_4 dst) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ”
  &&  (ucharArray.full dst (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((0 : Int))))
  ** (ucharArray.undef_seg dst (0 : Int) n)
) ∨
(
forall (dst : Int) (c : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (c = (0 : Int))) (PreH3 : (aligned_4 dst)) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def memset_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst : Int) (c : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (c = (0 : Int))) (PreH3 : (aligned_4 dst)) ,
  (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int))

noncomputable def memset_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (c = (0 : Int))) (PreH4 : (aligned_4 dst)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) ,
  (ucharArray.full dst (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ (c :: (@List.nil Int))))
  ** (ucharArray.undef_seg dst (i + 1) n)
|--
  “ ((0 : Int) <= n) ” &&
  “ (c = (0 : Int)) ” &&
  “ (aligned_4 dst) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ”
  &&  (ucharArray.full dst (i + 1) ((@repeat_Z Int) ((0 : Int)) ((i + 1))))
  ** (ucharArray.undef_seg dst (i + 1) n)
) ∨
(
forall (dst : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (c = (0 : Int))) (PreH4 : (aligned_4 dst)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1)))) ”
  &&  emp
)

noncomputable def memset_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (c = (0 : Int))) (PreH4 : (aligned_4 dst)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) ,
  ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1))))

noncomputable def memset_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (c = (0 : Int))) (PreH4 : (aligned_4 dst)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) ,
  (ucharArray.full dst i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (ucharArray.undef_seg dst i n)
|--
  “ (dst = dst) ” &&
  “ (aligned_4 dst) ”
  &&  (ucharArray.full dst n ((@repeat_Z Int) ((0 : Int)) (n)))
) ∨
(
forall (dst : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (c = (0 : Int))) (PreH4 : (aligned_4 dst)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) ,
  (ucharArray.full dst i ((@repeat_Z Int) ((0 : Int)) (i)))
|--
  (ucharArray.full dst n ((@repeat_Z Int) ((0 : Int)) (n)))
)

noncomputable def memset_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (c = (0 : Int))) (PreH4 : (aligned_4 dst)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) ,
  (ucharArray.full dst i ((@repeat_Z Int) ((0 : Int)) (i)))
|--
  (ucharArray.full dst n ((@repeat_Z Int) ((0 : Int)) (n)))

noncomputable def memset_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (c = (0 : Int))) (PreH4 : (aligned_4 dst)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) ,
  (ucharArray.full dst i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (ucharArray.undef_seg dst i n)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (c = (0 : Int)) ” &&
  “ (aligned_4 dst) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ”
  &&  (((dst + (i * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.undef_seg dst (i + 1) n)
  ** (ucharArray.full dst i ((@repeat_Z Int) ((0 : Int)) (i)))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (ucharArray.undef_full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)))
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (ucharArray.undef_full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (ucharArray.undef_full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (ucharArray.undef_full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
|--
  “ (((Znth (0 : Int) diff_l (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (0 : Int) diff_l (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (intArray.full p m tries)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)
|--
  “ (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) ”
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (intArray.full p m tries)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)
|--
  “ (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) ”
)

noncomputable def solver_safety_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (intArray.full p m tries)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)
|--
  “ (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (intArray.full p m tries)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)
|--
  “ ((-9223372036854775808) <= ((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (intArray.full p m tries)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((Znth i tries (0 : Int))) (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) (((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))))
  ** (intArray.full p m tries)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((Znth i tries (0 : Int))) (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) (((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))))
  ** (intArray.full p m tries)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
|--
  “ (((Znth (0 : Int) diff_l (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (0 : Int) diff_l (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (DifferenceReady tries n diff_l)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH11 : (aligned_4 cnt)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (ucharArray.undef_full cnt (sizeof(INT64) * 26))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (DifferenceReady tries n diff_l)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH11 : (aligned_4 cnt)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (ucharArray.undef_full cnt (sizeof(INT64) * 26))
|--
  “ (26 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 26) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (DifferenceReady tries n diff_l)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH11 : (aligned_4 cnt)) ,
  ((( &( "cover" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (int64Array.full cnt 26 ((@repeat_Z Int) ((0 : Int)) (26)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (DifferenceReady tries n diff_l)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH11 : (aligned_4 cnt)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cover" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (int64Array.full cnt 26 ((@repeat_Z Int) ((0 : Int)) (26)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "cover" ) )) # Int64 |-> (cover))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full cnt 26 out)
|--
  “ ((cover + (Znth j diff_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cover + (Znth j diff_l (0 : Int)))) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH13 : (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))) (PreH14 : ((0 : Int) <= cover)) (PreH15 : (cover <= (m + 1))) (PreH16 : (PartialSpec text tries j out)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "cover" ) )) # Int64 |-> (cover))
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (int64Array.full cnt 26 out)
|--
  “ (((Znth j text (0 : Int)) - 97) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j text (0 : Int)) - 97)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH13 : (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))) (PreH14 : ((0 : Int) <= cover)) (PreH15 : (cover <= (m + 1))) (PreH16 : (PartialSpec text tries j out)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "cover" ) )) # Int64 |-> (cover))
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (int64Array.full cnt 26 out)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH13 : (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))) (PreH14 : ((0 : Int) <= cover)) (PreH15 : (cover <= (m + 1))) (PreH16 : (PartialSpec text tries j out)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (int64Array.full cnt 26 out)
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "cover" ) )) # Int64 |-> (cover))
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
|--
  “ (((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH13 : (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))) (PreH14 : ((0 : Int) <= cover)) (PreH15 : (cover <= (m + 1))) (PreH16 : (PartialSpec text tries j out)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (int64Array.full cnt 26 ((@replace_Znth Int) (((Znth j text (0 : Int)) - 97)) (((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover)) (out)))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "cover" ) )) # Int64 |-> (cover))
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH13 : (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))) (PreH14 : ((0 : Int) <= cover)) (PreH15 : (cover <= (m + 1))) (PreH16 : (PartialSpec text tries j out)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (int64Array.full cnt 26 ((@replace_Znth Int) (((Znth j text (0 : Int)) - 97)) (((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover)) (out)))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "cover" ) )) # Int64 |-> (cover))
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i tries (0 : Int))) ∧ ((Znth i tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) ,
  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (int64Array.undef_full ( &( "diff" ) ) (n + 1))
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64)))) ”
  &&  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (ucharArray.undef_full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)))
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i tries (0 : Int))) ∧ ((Znth i tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) ,
  (int64Array.undef_full ( &( "diff" ) ) (n + 1))
|--
  “ (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64)))) ”
  &&  (ucharArray.undef_full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)))
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i tries (0 : Int))) ∧ ((Znth i tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) ,
  (int64Array.undef_full ( &( "diff" ) ) (n + 1))
|--
  “ (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64)))) ”

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i tries (0 : Int))) ∧ ((Znth i tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) ,
  (int64Array.undef_full ( &( "diff" ) ) (n + 1))
|--
  (ucharArray.undef_full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (retval : Int) ,
forall (PreH1 : (retval = (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) (PreH2 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (m = ((@Zlength Int) (tries)))) (PreH11 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  (ucharArray.full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT64) * (n + 1)))))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64)))) ”
  &&  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) (PreH2 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (m = ((@Zlength Int) (tries)))) (PreH11 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  (ucharArray.full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT64) * (n + 1)))))
|--
  (int64Array.full ( &( "diff" ) ) (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
)

noncomputable def solver_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) (PreH2 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (m = ((@Zlength Int) (tries)))) (PreH11 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  (ucharArray.full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT64) * (n + 1)))))
|--
  (int64Array.full ( &( "diff" ) ) (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
|--
  EX diff_l : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (DifferencePrefix tries n (0 : Int) diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(0 : Int)) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (0 : Int)))) ”
  &&  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(0 : Int)) <= (Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int)) <= (0 : Int)))) ” &&
  “ (DifferencePrefix tries n (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((n + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(0 : Int)) <= (Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int)) <= (0 : Int))))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  (DifferencePrefix tries n (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((Znth i tries (0 : Int))) (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) (((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))))
  ** (intArray.full p m tries)
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)
|--
  EX diff_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (DifferencePrefix tries n (i + 1) diff_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(i + 1)) <= (Znth k diff_l_2 (0 : Int))) ∧ ((Znth k diff_l_2 (0 : Int)) <= (i + 1)))) ”
  &&  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l_2)
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(i + 1)) <= (Znth k ((@replace_Znth Int) ((Znth i tries (0 : Int))) (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) (((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) ((Znth i tries (0 : Int))) (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) (((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))) (0 : Int)) <= (i + 1)))) ” &&
  “ (DifferencePrefix tries n (i + 1) ((@replace_Znth Int) ((Znth i tries (0 : Int))) (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) (((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(i + 1)) <= (Znth k ((@replace_Znth Int) ((Znth i tries (0 : Int))) (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) (((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) ((Znth i tries (0 : Int))) (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) (((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))) (0 : Int)) <= (i + 1))))

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (DifferencePrefix tries n (i + 1) ((@replace_Znth Int) ((Znth i tries (0 : Int))) (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) (((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
|--
  EX diff_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ (DifferenceReady tries n diff_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l_2 (0 : Int))) ∧ ((Znth k diff_l_2 (0 : Int)) <= (m + 1)))) ” &&
  “ (aligned_4 cnt) ”
  &&  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l_2)
  ** (ucharArray.undef_full cnt (sizeof(INT64) * 26))
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.undef_full cnt 26)
|--
  “ (aligned_4 cnt) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) <= (m + 1)))) ” &&
  “ (DifferenceReady tries n ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l))) ”
  &&  (ucharArray.undef_full cnt (sizeof(INT64) * 26))
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.undef_full cnt 26)
|--
  “ (aligned_4 cnt) ”

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.undef_full cnt 26)
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) <= (m + 1)))) ”

noncomputable def solver_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.undef_full cnt 26)
|--
  “ (DifferenceReady tries n ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l))) ”

noncomputable def solver_entail_wit_5_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.undef_full cnt 26)
|--
  (ucharArray.undef_full cnt (sizeof(INT64) * 26))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (aligned_4 cnt)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : (DifferenceReady tries n diff_l)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH12 : (aligned_4 cnt)) ,
  (ucharArray.full cnt (sizeof(INT64) * 26) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT64) * 26))))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
|--
  EX diff_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ (DifferenceReady tries n diff_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l_2 (0 : Int))) ∧ ((Znth k diff_l_2 (0 : Int)) <= (m + 1)))) ” &&
  “ (aligned_4 cnt) ”
  &&  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l_2)
  ** (int64Array.full cnt 26 ((@repeat_Z Int) ((0 : Int)) (26)))
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (aligned_4 cnt)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : (DifferenceReady tries n diff_l)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH12 : (aligned_4 cnt)) ,
  (ucharArray.full cnt (sizeof(INT64) * 26) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT64) * 26))))
|--
  (int64Array.full cnt 26 ((@repeat_Z Int) ((0 : Int)) (26)))
)

noncomputable def solver_entail_wit_6_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (aligned_4 cnt)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : (DifferenceReady tries n diff_l)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH12 : (aligned_4 cnt)) ,
  (ucharArray.full cnt (sizeof(INT64) * 26) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT64) * 26))))
|--
  (int64Array.full cnt 26 ((@repeat_Z Int) ((0 : Int)) (26)))

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (DifferenceReady tries n diff_l)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH11 : (aligned_4 cnt)) ,
  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (int64Array.full cnt 26 ((@repeat_Z Int) ((0 : Int)) (26)))
|--
  EX diff_l_2 : (List Int), EX out : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (DifferenceReady tries n diff_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l_2 (0 : Int))) ∧ ((Znth k diff_l_2 (0 : Int)) <= (m + 1)))) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (diff_l_2))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ (PartialSpec text tries (0 : Int) out) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= ((0 : Int) * (m + 1))))) ”
  &&  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l_2)
  ** (int64Array.full cnt 26 out)
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (DifferenceReady tries n diff_l)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH11 : (aligned_4 cnt)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k ((@repeat_Z Int) ((0 : Int)) (26)) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) (26)) (0 : Int)) <= ((0 : Int) * (m + 1))))) ” &&
  “ (PartialSpec text tries (0 : Int) ((@repeat_Z Int) ((0 : Int)) (26))) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (diff_l))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (DifferenceReady tries n diff_l)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH11 : (aligned_4 cnt)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k ((@repeat_Z Int) ((0 : Int)) (26)) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) (26)) (0 : Int)) <= ((0 : Int) * (m + 1)))))

noncomputable def solver_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (DifferenceReady tries n diff_l)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH11 : (aligned_4 cnt)) ,
  (PartialSpec text tries (0 : Int) ((@repeat_Z Int) ((0 : Int)) (26)))

noncomputable def solver_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (DifferenceReady tries n diff_l)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH11 : (aligned_4 cnt)) ,
  ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (diff_l)))))

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full cnt 26 out)
|--
  EX diff_l_2 : (List Int), EX out_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (DifferenceReady tries n diff_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l_2 (0 : Int))) ∧ ((Znth k diff_l_2 (0 : Int)) <= (m + 1)))) ” &&
  “ ((cover + (Znth j diff_l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l_2))))) ” &&
  “ ((0 : Int) <= (cover + (Znth j diff_l (0 : Int)))) ” &&
  “ ((cover + (Znth j diff_l (0 : Int))) <= (m + 1)) ” &&
  “ (PartialSpec text tries j out_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out_2 (0 : Int))) ∧ ((Znth k out_2 (0 : Int)) <= (j * (m + 1))))) ”
  &&  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l_2)
  ** (int64Array.full cnt 26 out_2)
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  TT && emp 
|--
  “ ((cover + (Znth j diff_l (0 : Int))) <= (m + 1)) ” &&
  “ ((0 : Int) <= (cover + (Znth j diff_l (0 : Int)))) ” &&
  “ ((cover + (Znth j diff_l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  ((cover + (Znth j diff_l (0 : Int))) <= (m + 1))

noncomputable def solver_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  ((0 : Int) <= (cover + (Znth j diff_l (0 : Int))))

noncomputable def solver_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  ((cover + (Znth j diff_l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH13 : (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))) (PreH14 : ((0 : Int) <= cover)) (PreH15 : (cover <= (m + 1))) (PreH16 : (PartialSpec text tries j out)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (int64Array.full cnt 26 ((@replace_Znth Int) (((Znth j text (0 : Int)) - 97)) (((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover)) (out)))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
|--
  EX diff_l_2 : (List Int), EX out_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (DifferenceReady tries n diff_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l_2 (0 : Int))) ∧ ((Znth k diff_l_2 (0 : Int)) <= (m + 1)))) ” &&
  “ (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l_2))))) ” &&
  “ ((0 : Int) <= cover) ” &&
  “ (cover <= (m + 1)) ” &&
  “ (PartialSpec text tries (j + 1) out_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out_2 (0 : Int))) ∧ ((Znth k out_2 (0 : Int)) <= ((j + 1) * (m + 1))))) ”
  &&  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l_2)
  ** (int64Array.full cnt 26 out_2)
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH13 : (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))) (PreH14 : ((0 : Int) <= cover)) (PreH15 : (cover <= (m + 1))) (PreH16 : (PartialSpec text tries j out)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k ((@replace_Znth Int) (((Znth j text (0 : Int)) - 97)) (((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover)) (out)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) (((Znth j text (0 : Int)) - 97)) (((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover)) (out)) (0 : Int)) <= ((j + 1) * (m + 1))))) ” &&
  “ (PartialSpec text tries (j + 1) ((@replace_Znth Int) (((Znth j text (0 : Int)) - 97)) (((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover)) (out))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH13 : (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))) (PreH14 : ((0 : Int) <= cover)) (PreH15 : (cover <= (m + 1))) (PreH16 : (PartialSpec text tries j out)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k ((@replace_Znth Int) (((Znth j text (0 : Int)) - 97)) (((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover)) (out)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) (((Znth j text (0 : Int)) - 97)) (((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover)) (out)) (0 : Int)) <= ((j + 1) * (m + 1)))))

noncomputable def solver_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH13 : (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))) (PreH14 : ((0 : Int) <= cover)) (PreH15 : (cover <= (m + 1))) (PreH16 : (PartialSpec text tries j out)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (PartialSpec text tries (j + 1) ((@replace_Znth Int) (((Znth j text (0 : Int)) - 97)) (((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover)) (out)))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (int64Array.full cnt 26 out)
|--
  EX out_2 : (List Int), EX diff_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_lib.Spec  text tries out_2) ” &&
  “ (((@Zlength Int) (diff_after)) = (n + 1)) ”
  &&  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full cnt 26 out_2)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_after)
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  TT && emp 
|--
  “ (((@Zlength Int) (diff_l)) = (n + 1)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_lib.Spec  text tries out) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (((@Zlength Int) (diff_l)) = (n + 1))

noncomputable def solver_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_lib.Spec  text tries out)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (ucharArray.undef_full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)))
|--
  “ ((0 : Int) <= (sizeof(INT64) * (n + 1))) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64)))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64)))) ”
  &&  (ucharArray.undef_full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (DifferencePrefix tries n i diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i))) ”
  &&  (((( &( "diff" ) ) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) diff_l (0 : Int))))
  ** (int64Array.missing_i ( &( "diff" ) ) (0 : Int) (0 : Int) (n + 1) diff_l)
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (DifferencePrefix tries n i diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i))) ”
  &&  (((( &( "diff" ) ) + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i ( &( "diff" ) ) (0 : Int) (0 : Int) (n + 1) diff_l)
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (DifferencePrefix tries n i diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i))) ”
  &&  (((p + (i * sizeof(INT)))) # Int |-> ((Znth i tries (0 : Int))))
  ** (intArray.missing_i p i (0 : Int) m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (DifferencePrefix tries n i diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i))) ”
  &&  (((p + (i * sizeof(INT)))) # Int |-> ((Znth i tries (0 : Int))))
  ** (intArray.missing_i p i (0 : Int) m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (DifferencePrefix tries n i diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i))) ”
  &&  (((( &( "diff" ) ) + ((Znth i tries (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int))))
  ** (int64Array.missing_i ( &( "diff" ) ) (Znth i tries (0 : Int)) (0 : Int) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (intArray.full p m tries)
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (intArray.full p m tries)
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (DifferencePrefix tries n i diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i))) ”
  &&  (((( &( "diff" ) ) + ((Znth i tries (0 : Int)) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i ( &( "diff" ) ) (Znth i tries (0 : Int)) (0 : Int) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (intArray.full p m tries)
  ** (charArray.full s n text)
  ** (int64Array.undef_full cnt 26)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
|--
  “ (i >= m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (DifferencePrefix tries n i diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i))) ”
  &&  (((( &( "diff" ) ) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) diff_l (0 : Int))))
  ** (int64Array.missing_i ( &( "diff" ) ) (0 : Int) (0 : Int) (n + 1) diff_l)
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)
|--
  “ (i >= m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (DifferencePrefix tries n i diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i))) ”
  &&  (((( &( "diff" ) ) + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i ( &( "diff" ) ) (0 : Int) (0 : Int) (n + 1) diff_l)
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.undef_full cnt 26)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (DifferenceReady tries n diff_l)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH11 : (aligned_4 cnt)) ,
  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (ucharArray.undef_full cnt (sizeof(INT64) * 26))
|--
  “ ((0 : Int) <= (sizeof(INT64) * 26)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (aligned_4 cnt) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ (DifferenceReady tries n diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1)))) ” &&
  “ (aligned_4 cnt) ”
  &&  (ucharArray.undef_full cnt (sizeof(INT64) * 26))
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (int64Array.full cnt 26 out)
|--
  “ (j < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ (DifferenceReady tries n diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1)))) ” &&
  “ (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l))))) ” &&
  “ ((0 : Int) <= cover) ” &&
  “ (cover <= (m + 1)) ” &&
  “ (PartialSpec text tries j out) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1))))) ”
  &&  (((( &( "diff" ) ) + (j * sizeof(INT64)))) # Int64 |-> ((Znth j diff_l (0 : Int))))
  ** (int64Array.missing_i ( &( "diff" ) ) j (0 : Int) (n + 1) diff_l)
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full cnt 26 out)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH13 : (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))) (PreH14 : ((0 : Int) <= cover)) (PreH15 : (cover <= (m + 1))) (PreH16 : (PartialSpec text tries j out)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (int64Array.full cnt 26 out)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (DifferenceReady tries n diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1)))) ” &&
  “ (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l))))) ” &&
  “ ((0 : Int) <= cover) ” &&
  “ (cover <= (m + 1)) ” &&
  “ (PartialSpec text tries j out) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1))))) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char |-> ((Znth j text (0 : Int))))
  ** (charArray.missing_i s j (0 : Int) n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (int64Array.full cnt 26 out)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH13 : (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))) (PreH14 : ((0 : Int) <= cover)) (PreH15 : (cover <= (m + 1))) (PreH16 : (PartialSpec text tries j out)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (int64Array.full cnt 26 out)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (DifferenceReady tries n diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1)))) ” &&
  “ (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l))))) ” &&
  “ ((0 : Int) <= cover) ” &&
  “ (cover <= (m + 1)) ” &&
  “ (PartialSpec text tries j out) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1))))) ”
  &&  (((cnt + (((Znth j text (0 : Int)) - 97) * sizeof(INT64)))) # Int64 |-> ((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int))))
  ** (int64Array.missing_i cnt ((Znth j text (0 : Int)) - 97) (0 : Int) 26 out)
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH13 : (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))) (PreH14 : ((0 : Int) <= cover)) (PreH15 : (cover <= (m + 1))) (PreH16 : (PartialSpec text tries j out)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (int64Array.full cnt 26 out)
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (DifferenceReady tries n diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1)))) ” &&
  “ (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l))))) ” &&
  “ ((0 : Int) <= cover) ” &&
  “ (cover <= (m + 1)) ” &&
  “ (PartialSpec text tries j out) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1))))) ”
  &&  (((cnt + (((Znth j text (0 : Int)) - 97) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i cnt ((Znth j text (0 : Int)) - 97) (0 : Int) 26 out)
  ** (charArray.full s n text)
  ** (intArray.full p m tries)
  ** (int64Array.full ( &( "diff" ) ) (n + 1) diff_l)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_memset_safety_wit_1 : memset_safety_wit_1 (programVariables := programVariables)
  proof_of_memset_safety_wit_2 : memset_safety_wit_2 (programVariables := programVariables)
  proof_of_memset_partial_solve_wit_1 : memset_partial_solve_wit_1 (programVariables := programVariables)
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
  proof_of_memset_entail_wit_1 : memset_entail_wit_1 (programVariables := programVariables)
  proof_of_memset_entail_wit_2 : memset_entail_wit_2 (programVariables := programVariables)
  proof_of_memset_return_wit_1 : memset_return_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal
