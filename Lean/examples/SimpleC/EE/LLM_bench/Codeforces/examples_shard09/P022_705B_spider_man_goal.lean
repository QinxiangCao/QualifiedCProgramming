import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P022_705B_spider_man_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def next_parity_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (par : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= par)) (PreH2 : (par <= 1)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)) ,
  ((( &( "par" ) )) # Int |-> (par))
  ** ((( &( "a" ) )) # Int64 |-> (a))
|--
  “ ((par + (a - 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (par + (a - 1))) ”

noncomputable def next_parity_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (par : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= par)) (PreH2 : (par <= 1)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)) ,
  ((( &( "par" ) )) # Int |-> (par))
  ** ((( &( "a" ) )) # Int64 |-> (a))
|--
  “ ((a - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (a - 1)) ”

noncomputable def next_parity_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (par : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= par)) (PreH2 : (par <= 1)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)) ,
  ((( &( "par" ) )) # Int |-> (par))
  ** ((( &( "a" ) )) # Int64 |-> (a))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_parity_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (par : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= par)) (PreH2 : (par <= 1)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)) ,
  ((( &( "par" ) )) # Int |-> (par))
  ** ((( &( "a" ) )) # Int64 |-> (a))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_parity_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (par : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= par)) (PreH2 : (par <= 1)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)) ,
  TT && emp 
|--
  “ (NextParity par a (Z.land (par + (a - 1)) 1)) ”
  &&  emp
) ∨
(
forall (par : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= par)) (PreH2 : (par <= 1)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)) ,
  TT && emp 
|--
  “ (NextParity par a (Z.land (par + (a - 1)) 1)) ”
  &&  emp
)

noncomputable def next_parity_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (par : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= par)) (PreH2 : (par <= 1)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)) ,
  (NextParity par a (Z.land (par + (a - 1)) 1))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i added_values (0 : Int))) ∧ ((Znth i added_values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (added_values)))) ,
  ((( &( "par" ) )) # Int |->_)
  ** ((( &( "added" ) )) # Ptr |-> (added))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.full added n added_values)
  ** (intArray.full_shape out n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i added_values (0 : Int))) ∧ ((Znth i added_values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (added_values)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "par" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "added" ) )) # Ptr |-> (added))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.full added n added_values)
  ** (intArray.full_shape out n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (NextParity par (Znth i added_values (0 : Int)) retval)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (added_values)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (int64Array.full added n added_values)
  ** ((( &( "added" ) )) # Ptr |-> (added))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "par" ) )) # Int |-> (retval))
  ** (intArray.full out i written)
  ** (intArray.undef_seg out i n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (NextParity par (Znth i added_values (0 : Int)) retval)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (added_values)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (int64Array.full added n added_values)
  ** ((( &( "added" ) )) # Ptr |-> (added))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "par" ) )) # Int |-> (retval))
  ** (intArray.full out i written)
  ** (intArray.undef_seg out i n)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (NextParity par (Znth i added_values (0 : Int)) retval)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (added_values)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (intArray.full out (i + 1) (written ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg out (i + 1) n)
  ** (int64Array.full added n added_values)
  ** ((( &( "added" ) )) # Ptr |-> (added))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "par" ) )) # Int |-> (retval))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (NextParity par (Znth i added_values (0 : Int)) retval)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (added_values)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (intArray.full out (i + 1) (written ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg out (i + 1) n)
  ** (int64Array.full added n added_values)
  ** ((( &( "added" ) )) # Ptr |-> (added))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "par" ) )) # Int |-> (retval))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (NextParity par (Znth i added_values (0 : Int)) retval)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (added_values)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (intArray.full out (i + 1) (written ++ (2 :: (@List.nil Int))))
  ** (intArray.undef_seg out (i + 1) n)
  ** (int64Array.full added n added_values)
  ** ((( &( "added" ) )) # Ptr |-> (added))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "par" ) )) # Int |-> (retval))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (NextParity par (Znth i added_values (0 : Int)) retval)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (added_values)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (intArray.full out (i + 1) (written ++ (2 :: (@List.nil Int))))
  ** (intArray.undef_seg out (i + 1) n)
  ** (int64Array.full added n added_values)
  ** ((( &( "added" ) )) # Ptr |-> (added))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "par" ) )) # Int |-> (retval))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i added_values (0 : Int))) ∧ ((Znth i added_values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (added_values)))) ,
  (int64Array.full added n added_values)
  ** (intArray.full_shape out n)
|--
  EX written : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (added_values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (SpiderPrefixState ((@sublist Int) ((0 : Int)) ((0 : Int)) (added_values)) written (0 : Int)) ”
  &&  (int64Array.full added n added_values)
  ** (intArray.full out (0 : Int) written)
  ** (intArray.undef_seg out (0 : Int) n)
) ∨
(
forall (added_values : (List Int)) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i added_values (0 : Int))) ∧ ((Znth i added_values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (added_values)))) ,
  (intArray.full_shape out n)
|--
  “ (SpiderPrefixState ((@sublist Int) ((0 : Int)) ((0 : Int)) (added_values)) (@List.nil Int) (0 : Int)) ”
  &&  (intArray.undef_seg out (0 : Int) n)
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i added_values (0 : Int))) ∧ ((Znth i added_values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (added_values)))) ,
  (intArray.full_shape out n)
|--
  “ (SpiderPrefixState ((@sublist Int) ((0 : Int)) ((0 : Int)) (added_values)) (@List.nil Int) (0 : Int)) ”

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i added_values (0 : Int))) ∧ ((Znth i added_values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (added_values)))) ,
  (intArray.full_shape out n)
|--
  (intArray.undef_seg out (0 : Int) n)

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (NextParity par (Znth i added_values (0 : Int)) retval)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (added_values)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (intArray.full out (i + 1) (written ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg out (i + 1) n)
  ** (int64Array.full added n added_values)
|--
  EX written_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (added_values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (SpiderPrefixState ((@sublist Int) ((0 : Int)) ((i + 1)) (added_values)) written_2 retval) ”
  &&  (int64Array.full added n added_values)
  ** (intArray.full out (i + 1) written_2)
  ** (intArray.undef_seg out (i + 1) n)
) ∨
(
forall (added_values : (List Int)) (n : Int) (written : (List Int)) (i : Int) (par : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (NextParity par (Znth i added_values (0 : Int)) retval)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (added_values)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  TT && emp 
|--
  “ (SpiderPrefixState ((@sublist Int) ((0 : Int)) ((i + 1)) (added_values)) (written ++ (1 :: (@List.nil Int))) retval) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (n : Int) (written : (List Int)) (i : Int) (par : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (NextParity par (Znth i added_values (0 : Int)) retval)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (added_values)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (SpiderPrefixState ((@sublist Int) ((0 : Int)) ((i + 1)) (added_values)) (written ++ (1 :: (@List.nil Int))) retval)

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (NextParity par (Znth i added_values (0 : Int)) retval)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (added_values)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (intArray.full out (i + 1) (written ++ (2 :: (@List.nil Int))))
  ** (intArray.undef_seg out (i + 1) n)
  ** (int64Array.full added n added_values)
|--
  EX written_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (added_values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (SpiderPrefixState ((@sublist Int) ((0 : Int)) ((i + 1)) (added_values)) written_2 retval) ”
  &&  (int64Array.full added n added_values)
  ** (intArray.full out (i + 1) written_2)
  ** (intArray.undef_seg out (i + 1) n)
) ∨
(
forall (added_values : (List Int)) (n : Int) (written : (List Int)) (i : Int) (par : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (NextParity par (Znth i added_values (0 : Int)) retval)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (added_values)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  TT && emp 
|--
  “ (SpiderPrefixState ((@sublist Int) ((0 : Int)) ((i + 1)) (added_values)) (written ++ (2 :: (@List.nil Int))) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (n : Int) (written : (List Int)) (i : Int) (par : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (NextParity par (Znth i added_values (0 : Int)) retval)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (added_values)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (SpiderPrefixState ((@sublist Int) ((0 : Int)) ((i + 1)) (added_values)) (written ++ (2 :: (@List.nil Int))) (0 : Int))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (added_values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (int64Array.full added n added_values)
  ** (intArray.full out i written)
  ** (intArray.undef_seg out i n)
|--
  EX result : (List Int),
  “ (Spec added_values result) ”
  &&  (int64Array.full added n added_values)
  ** (intArray.full out n result)
) ∨
(
forall (added_values : (List Int)) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (added_values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (intArray.full out i written)
|--
  EX result : (List Int),
  “ (Spec added_values result) ”
  &&  (intArray.full out n result)
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (added_values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (int64Array.full added n added_values)
  ** (intArray.full out i written)
  ** (intArray.undef_seg out i n)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (added_values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par) ”
  &&  (((added + (i * sizeof(INT64)))) # Int64 |-> ((Znth i added_values (0 : Int))))
  ** (int64Array.missing_i added i (0 : Int) n added_values)
  ** (intArray.full out i written)
  ** (intArray.undef_seg out i n)

noncomputable def solver_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (added_values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (int64Array.full added n added_values)
  ** ((( &( "added" ) )) # Ptr |-> (added))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "par" ) )) # Int |-> (par))
  ** (intArray.full out i written)
  ** (intArray.undef_seg out i n)
|--
  “ (par <= 1) ” &&
  “ ((0 : Int) <= par) ”
) ∨
(
forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) ,
forall (PreH1 : (par <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (par >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (n = ((@Zlength Int) (added_values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (int64Array.full added n added_values)
  ** ((( &( "added" ) )) # Ptr |-> (added))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "par" ) )) # Int |-> (par))
  ** (intArray.full out i written)
  ** (intArray.undef_seg out i n)
|--
  “ ((0 : Int) <= par) ” &&
  “ (par <= 1) ”
)

noncomputable def solver_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) ,
forall (PreH1 : (par <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (par >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (n = ((@Zlength Int) (added_values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (int64Array.full added n added_values)
  ** ((( &( "added" ) )) # Ptr |-> (added))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "par" ) )) # Int |-> (par))
  ** (intArray.full out i written)
  ** (intArray.undef_seg out i n)
|--
  “ ((0 : Int) <= par) ”

noncomputable def solver_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) ,
forall (PreH1 : (par <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (par >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (n = ((@Zlength Int) (added_values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (int64Array.full added n added_values)
  ** ((( &( "added" ) )) # Ptr |-> (added))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "par" ) )) # Int |-> (par))
  ** (intArray.full out i written)
  ** (intArray.undef_seg out i n)
|--
  “ (par <= 1) ”

noncomputable def solver_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (added_values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (int64Array.full added n added_values)
  ** (intArray.full out i written)
  ** (intArray.undef_seg out i n)
|--
  “ ((0 : Int) <= par) ” &&
  “ (par <= 1) ” &&
  “ (1 <= (Znth i added_values (0 : Int))) ” &&
  “ ((Znth i added_values (0 : Int)) <= 1000000000) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (added_values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par) ”
  &&  (int64Array.full added n added_values)
  ** (intArray.full out i written)
  ** (intArray.undef_seg out i n)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_2_pure (programVariables := programVariables) -> solver_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (NextParity par (Znth i added_values (0 : Int)) retval)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (added_values)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (int64Array.full added n added_values)
  ** (intArray.full out i written)
  ** (intArray.undef_seg out i n)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (NextParity par (Znth i added_values (0 : Int)) retval) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (added_values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par) ”
  &&  (((out + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out (i + 1) n)
  ** (int64Array.full added n added_values)
  ** (intArray.full out i written)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (added_values : (List Int)) (added : Int) (n : Int) (out : Int) (written : (List Int)) (i : Int) (par : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (NextParity par (Znth i added_values (0 : Int)) retval)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (added_values)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par)) ,
  (int64Array.full added n added_values)
  ** (intArray.full out i written)
  ** (intArray.undef_seg out i n)
|--
  “ (retval = (0 : Int)) ” &&
  “ (NextParity par (Znth i added_values (0 : Int)) retval) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (added_values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j added_values (0 : Int))) ∧ ((Znth j added_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (SpiderPrefixState ((@sublist Int) ((0 : Int)) (i) (added_values)) written par) ”
  &&  (((out + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out (i + 1) n)
  ** (int64Array.full added n added_values)
  ** (intArray.full out i written)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_next_parity_safety_wit_1 : next_parity_safety_wit_1 (programVariables := programVariables)
  proof_of_next_parity_safety_wit_2 : next_parity_safety_wit_2 (programVariables := programVariables)
  proof_of_next_parity_safety_wit_3 : next_parity_safety_wit_3 (programVariables := programVariables)
  proof_of_next_parity_safety_wit_4 : next_parity_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_next_parity_return_wit_1 : next_parity_return_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_goal
