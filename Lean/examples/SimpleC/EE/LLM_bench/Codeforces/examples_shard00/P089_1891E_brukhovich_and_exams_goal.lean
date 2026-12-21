import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program
open CF00P089
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P089_1891E_brukhovich_and_exams_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def gcdll_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (g : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : (GcdResult a_2 b_2 g)) (PreH6 : (GcdResult a b g)) (PreH7 : (b_2 ≠ (0 : Int))) ,
  ((( &( "t" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
|--
  “ ((a_2 ≠ (-9223372036854775808)) ∨ (b_2 ≠ (-1))) ” &&
  “ (b_2 ≠ (0 : Int)) ”

noncomputable def gcdll_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) ,
  TT && emp 
|--
  EX g : Int,
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (GcdResult a b g) ” &&
  “ (GcdResult a b g) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) ,
  TT && emp 
|--
  EX g : Int,
  “ (GcdResult a b g) ” &&
  “ (GcdResult a b g) ”
  &&  emp
)

noncomputable def gcdll_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (g : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : (GcdResult a_2 b_2 g)) (PreH6 : (GcdResult a b g)) (PreH7 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  EX g_2 : Int,
  “ ((0 : Int) <= b_2) ” &&
  “ (b_2 <= 1000000000) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ” &&
  “ ((Z.rem a_2 b_2) <= 1000000000) ” &&
  “ (GcdResult b_2 (Z.rem a_2 b_2) g_2) ” &&
  “ (GcdResult a b g_2) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (g : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : (GcdResult a_2 b_2 g)) (PreH6 : (GcdResult a b g)) (PreH7 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  EX g_2 : Int,
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ” &&
  “ ((Z.rem a_2 b_2) <= 1000000000) ” &&
  “ (GcdResult b_2 (Z.rem a_2 b_2) g_2) ” &&
  “ (GcdResult a b g_2) ”
  &&  emp
)

noncomputable def gcdll_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (g : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : (GcdResult a_2 b_2 g)) (PreH6 : (GcdResult a b g)) (PreH7 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (GcdResult a b a_2) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (g : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : (GcdResult a_2 b_2 g)) (PreH6 : (GcdResult a b g)) (PreH7 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (GcdResult a b a_2) ”
  &&  emp
)

noncomputable def gcdll_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (g : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : (GcdResult a_2 b_2 g)) (PreH6 : (GcdResult a b g)) (PreH7 : (b_2 = (0 : Int))) ,
  (GcdResult a b a_2)

noncomputable def cmpi_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (A : Int) (B : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x <= 100000)) (PreH3 : ((0 : Int) <= y)) (PreH4 : (y <= 100000)) ,
  ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "B" ) )) # Ptr |-> (B))
  ** ((A) # Int |-> (x))
  ** ((B) # Int |-> (y))
|--
  “ ((x - y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x - y)) ”

noncomputable def cmpi_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (A : Int) (B : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x <= 100000)) (PreH3 : ((0 : Int) <= y)) (PreH4 : (y <= 100000)) ,
  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y))
|--
  “ ((x - y) = (x - y)) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "allone" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "allone" ) )) # Int |-> (1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "allone" ) )) # Int |-> (allone))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "allone" ) )) # Int |-> (allone))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "allone" ) )) # Int |-> ((0 : Int)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "allone" ) )) # Int |-> ((0 : Int)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "allone" ) )) # Int |-> (allone))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "allone" ) )) # Int |-> (allone))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (k = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) (PreH13 : (allone ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (k ≠ n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) (PreH13 : (allone ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** (int64Array.full a n values)
|--
  “ ((n - k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - k)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone)) (PreH12 : (allone = (0 : Int))) ,
  ((( &( "two" ) )) # Int |->_)
  ** ((( &( "sad" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone)) (PreH12 : (allone = (0 : Int))) ,
  ((( &( "sad" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone)) (PreH12 : (allone = (0 : Int))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "two" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "sad" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH6 : (allone = (0 : Int))) (PreH7 : (two = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad <= i)) (PreH13 : (CoprimeEdgePrefixCount values i sad)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** (int64Array.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH6 : (allone = (0 : Int))) (PreH7 : (two = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad <= i)) (PreH13 : (CoprimeEdgePrefixCount values i sad)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (two = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : ((0 : Int) <= sad)) (PreH13 : (sad <= i)) (PreH14 : (CoprimeEdgePrefixCount values i sad)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (two = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : ((0 : Int) <= sad)) (PreH13 : (sad <= i)) (PreH14 : (CoprimeEdgePrefixCount values i sad)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) (retval : Int) ,
forall (PreH1 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (two = (0 : Int))) (PreH10 : (AllOnePrefix values n allone)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad <= i)) (PreH15 : (CoprimeEdgePrefixCount values i sad)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (two = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : ((0 : Int) <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
|--
  “ ((sad + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sad + 1)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (two = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : ((0 : Int) <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (two = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : ((0 : Int) <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> ((sad + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (two = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : ((0 : Int) <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> ((sad + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (two = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : ((0 : Int) <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (two = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : ((0 : Int) <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (two = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : ((0 : Int) <= sad)) (PreH13 : (sad <= i)) (PreH14 : (CoprimeEdgePrefixCount values i sad)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (n < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= n)) (PreH16 : (PairSavingsPrefix values n two)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (n))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
|--
  “ False ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : (i = (0 : Int))) (PreH17 : (PairSavingsPrefix values i two)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
|--
  “ False ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : ((Znth (i - 1) values (0 : Int)) = 1)) (PreH17 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : ((Znth i values (0 : Int)) = 1)) (PreH17 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : (i = (0 : Int))) (PreH17 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : ((Znth i values (0 : Int)) = 1)) (PreH18 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
|--
  “ False ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : ((Znth (i - 1) values (0 : Int)) = 1)) (PreH18 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : ((Znth (i - 1) values (0 : Int)) = 1)) (PreH18 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : ((Znth i values (0 : Int)) = 1)) (PreH18 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : ((Znth i values (0 : Int)) = 1)) (PreH18 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : (i = (0 : Int))) (PreH18 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : (i = (0 : Int))) (PreH18 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : ((Znth (i - 1) values (0 : Int)) = 1)) (PreH18 : (PairSavingsPrefix values i two)) ,
  ((( &( "run" ) )) # Int |->_)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : (i = (0 : Int))) (PreH18 : (PairSavingsPrefix values i two)) ,
  ((( &( "run" ) )) # Int |->_)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH6 : (allone = (0 : Int))) (PreH7 : (AllOnePrefix values n allone)) (PreH8 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH9 : ((0 : Int) <= sad)) (PreH10 : (sad < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= two)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run <= (i + 1))) (PreH16 : (PairRunSuffix values (i + 1) run)) (PreH17 : (scan_savings = (two + (Z.quot run 2)))) (PreH18 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
  ** (int64Array.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH6 : (allone = (0 : Int))) (PreH7 : (AllOnePrefix values n allone)) (PreH8 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH9 : ((0 : Int) <= sad)) (PreH10 : (sad < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= two)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run <= (i + 1))) (PreH16 : (PairRunSuffix values (i + 1) run)) (PreH17 : (scan_savings = (two + (Z.quot run 2)))) (PreH18 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((0 : Int) <= run)) (PreH16 : (run <= (i + 1))) (PreH17 : (PairRunSuffix values (i + 1) run)) (PreH18 : (scan_savings = (two + (Z.quot run 2)))) (PreH19 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
  ** (int64Array.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((0 : Int) <= run)) (PreH16 : (run <= (i + 1))) (PreH17 : (PairRunSuffix values (i + 1) run)) (PreH18 : (scan_savings = (two + (Z.quot run 2)))) (PreH19 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((0 : Int) <= run)) (PreH16 : (run <= (i + 1))) (PreH17 : (PairRunSuffix values (i + 1) run)) (PreH18 : (scan_savings = (two + (Z.quot run 2)))) (PreH19 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((0 : Int) <= run)) (PreH17 : (run <= (i + 1))) (PreH18 : (PairRunSuffix values (i + 1) run)) (PreH19 : (scan_savings = (two + (Z.quot run 2)))) (PreH20 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((0 : Int) <= run)) (PreH17 : (run <= (i + 1))) (PreH18 : (PairRunSuffix values (i + 1) run)) (PreH19 : (scan_savings = (two + (Z.quot run 2)))) (PreH20 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH2 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (AllOnePrefix values n allone)) (PreH11 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH12 : ((0 : Int) <= sad)) (PreH13 : (sad < n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= two)) (PreH17 : ((0 : Int) <= run)) (PreH18 : (run <= (i + 1))) (PreH19 : (PairRunSuffix values (i + 1) run)) (PreH20 : (scan_savings = (two + (Z.quot run 2)))) (PreH21 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((run + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (run + 1)) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((two + (Z.quot run 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (two + (Z.quot run 2))) ”
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((two + (Z.quot run 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (two + (Z.quot run 2))) ”
)

noncomputable def solver_safety_wit_50_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((two + (Z.quot run 2)) <= INT_MAX) ”

noncomputable def solver_safety_wit_50_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((INT_MIN) <= (two + (Z.quot run 2))) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((run ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> ((two + (Z.quot run 2))))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> ((run + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> ((run + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> ((two + (Z.quot run 2))))
  ** ((( &( "run" ) )) # Int |-> ((0 : Int)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> ((two + (Z.quot run 2))))
  ** ((( &( "run" ) )) # Int |-> ((0 : Int)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((0 : Int) <= run)) (PreH16 : (run <= (i + 1))) (PreH17 : (PairRunSuffix values (i + 1) run)) (PreH18 : (scan_savings = (two + (Z.quot run 2)))) (PreH19 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
  ** (int64Array.full a n values)
|--
  “ ((two + (Z.quot run 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (two + (Z.quot run 2))) ”
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((0 : Int) <= run)) (PreH16 : (run <= (i + 1))) (PreH17 : (PairRunSuffix values (i + 1) run)) (PreH18 : (scan_savings = (two + (Z.quot run 2)))) (PreH19 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
  ** (int64Array.full a n values)
|--
  “ ((two + (Z.quot run 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (two + (Z.quot run 2))) ”
)

noncomputable def solver_safety_wit_58_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((0 : Int) <= run)) (PreH16 : (run <= (i + 1))) (PreH17 : (PairRunSuffix values (i + 1) run)) (PreH18 : (scan_savings = (two + (Z.quot run 2)))) (PreH19 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
  ** (int64Array.full a n values)
|--
  “ ((two + (Z.quot run 2)) <= INT_MAX) ”

noncomputable def solver_safety_wit_58_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((0 : Int) <= run)) (PreH16 : (run <= (i + 1))) (PreH17 : (PairRunSuffix values (i + 1) run)) (PreH18 : (scan_savings = (two + (Z.quot run 2)))) (PreH19 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
  ** (int64Array.full a n values)
|--
  “ ((INT_MIN) <= (two + (Z.quot run 2))) ”

noncomputable def solver_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((0 : Int) <= run)) (PreH16 : (run <= (i + 1))) (PreH17 : (PairRunSuffix values (i + 1) run)) (PreH18 : (scan_savings = (two + (Z.quot run 2)))) (PreH19 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
  ** (int64Array.full a n values)
|--
  “ ((run ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((0 : Int) <= run)) (PreH16 : (run <= (i + 1))) (PreH17 : (PairRunSuffix values (i + 1) run)) (PreH18 : (scan_savings = (two + (Z.quot run 2)))) (PreH19 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
  ** (int64Array.full a n values)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((Znth (i + 1) values (0 : Int)) = 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((0 : Int) <= run)) (PreH17 : (run <= (i + 1))) (PreH18 : (PairRunSuffix values (i + 1) run)) (PreH19 : (scan_savings = (two + (Z.quot run 2)))) (PreH20 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((two + (Z.quot run 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (two + (Z.quot run 2))) ”
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((Znth (i + 1) values (0 : Int)) = 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((0 : Int) <= run)) (PreH17 : (run <= (i + 1))) (PreH18 : (PairRunSuffix values (i + 1) run)) (PreH19 : (scan_savings = (two + (Z.quot run 2)))) (PreH20 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((two + (Z.quot run 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (two + (Z.quot run 2))) ”
)

noncomputable def solver_safety_wit_61_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((Znth (i + 1) values (0 : Int)) = 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((0 : Int) <= run)) (PreH17 : (run <= (i + 1))) (PreH18 : (PairRunSuffix values (i + 1) run)) (PreH19 : (scan_savings = (two + (Z.quot run 2)))) (PreH20 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((two + (Z.quot run 2)) <= INT_MAX) ”

noncomputable def solver_safety_wit_61_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((Znth (i + 1) values (0 : Int)) = 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((0 : Int) <= run)) (PreH17 : (run <= (i + 1))) (PreH18 : (PairRunSuffix values (i + 1) run)) (PreH19 : (scan_savings = (two + (Z.quot run 2)))) (PreH20 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((INT_MIN) <= (two + (Z.quot run 2))) ”

noncomputable def solver_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((Znth (i + 1) values (0 : Int)) = 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((0 : Int) <= run)) (PreH17 : (run <= (i + 1))) (PreH18 : (PairRunSuffix values (i + 1) run)) (PreH19 : (scan_savings = (two + (Z.quot run 2)))) (PreH20 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((run ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((Znth (i + 1) values (0 : Int)) = 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((0 : Int) <= run)) (PreH17 : (run <= (i + 1))) (PreH18 : (PairRunSuffix values (i + 1) run)) (PreH19 : (scan_savings = (two + (Z.quot run 2)))) (PreH20 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((0 : Int) <= run)) (PreH16 : (run <= (i + 1))) (PreH17 : (PairRunSuffix values (i + 1) run)) (PreH18 : (scan_savings = (two + (Z.quot run 2)))) (PreH19 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> ((two + (Z.quot run 2))))
  ** ((( &( "run" ) )) # Int |-> (run))
  ** (int64Array.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_65 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((0 : Int) <= run)) (PreH16 : (run <= (i + 1))) (PreH17 : (PairRunSuffix values (i + 1) run)) (PreH18 : (scan_savings = (two + (Z.quot run 2)))) (PreH19 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> ((two + (Z.quot run 2))))
  ** ((( &( "run" ) )) # Int |-> (run))
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_66 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((Znth (i + 1) values (0 : Int)) = 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((0 : Int) <= run)) (PreH17 : (run <= (i + 1))) (PreH18 : (PairRunSuffix values (i + 1) run)) (PreH19 : (scan_savings = (two + (Z.quot run 2)))) (PreH20 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> ((two + (Z.quot run 2))))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_67 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((Znth (i + 1) values (0 : Int)) = 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((0 : Int) <= run)) (PreH17 : (run <= (i + 1))) (PreH18 : (PairRunSuffix values (i + 1) run)) (PreH19 : (scan_savings = (two + (Z.quot run 2)))) (PreH20 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> ((two + (Z.quot run 2))))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_68 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (two : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : (PairSavingsPrefix values n two)) (PreH11 : (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int))) (PreH12 : ((0 : Int) <= sad)) (PreH13 : (sad < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= n)) ,
  ((( &( "oc" ) )) # Int |->_)
  ** (intArray.undef_full retval n)
  ** ((( &( "ones" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_69 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (two : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : (PairSavingsPrefix values n two)) (PreH11 : (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int))) (PreH12 : ((0 : Int) <= sad)) (PreH13 : (sad < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "oc" ) )) # Int |-> ((0 : Int)))
  ** (intArray.undef_full retval n)
  ** ((( &( "ones" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_70 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (n < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= n)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH16 : (PairSavingsPrefix values n two)) (PreH17 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH18 : (JointPairBlockPrefix values n sad two blocks)) (PreH19 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH20 : ((0 : Int) <= sad)) (PreH21 : (sad < n)) (PreH22 : ((0 : Int) <= two)) (PreH23 : ((2 * two) <= n)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "i" ) )) # Int |-> (n))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ False ”

noncomputable def solver_safety_wit_71 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : (i = (0 : Int))) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ False ”

noncomputable def solver_safety_wit_72 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth (i - 1) values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_73 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth i values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_74 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : (i = (0 : Int))) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_75 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : ((Znth i values (0 : Int)) ≠ 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH18 : (PairSavingsPrefix values n two)) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH20 : (JointPairBlockPrefix values i sad two blocks)) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad < n)) (PreH24 : ((0 : Int) <= two)) (PreH25 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ False ”

noncomputable def solver_safety_wit_76 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : ((Znth (i - 1) values (0 : Int)) ≠ 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH18 : (PairSavingsPrefix values n two)) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH20 : (JointPairBlockPrefix values i sad two blocks)) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad < n)) (PreH24 : ((0 : Int) <= two)) (PreH25 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_77 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : ((Znth (i - 1) values (0 : Int)) ≠ 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH18 : (PairSavingsPrefix values n two)) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH20 : (JointPairBlockPrefix values i sad two blocks)) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad < n)) (PreH24 : ((0 : Int) <= two)) (PreH25 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_78 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : ((Znth i values (0 : Int)) ≠ 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH18 : (PairSavingsPrefix values n two)) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH20 : (JointPairBlockPrefix values i sad two blocks)) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad < n)) (PreH24 : ((0 : Int) <= two)) (PreH25 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_79 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : ((Znth i values (0 : Int)) ≠ 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH18 : (PairSavingsPrefix values n two)) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH20 : (JointPairBlockPrefix values i sad two blocks)) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad < n)) (PreH24 : ((0 : Int) <= two)) (PreH25 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_80 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (i = (0 : Int))) (PreH17 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH18 : (PairSavingsPrefix values n two)) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH20 : (JointPairBlockPrefix values i sad two blocks)) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad < n)) (PreH24 : ((0 : Int) <= two)) (PreH25 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_81 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (i = (0 : Int))) (PreH17 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH18 : (PairSavingsPrefix values n two)) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH20 : (JointPairBlockPrefix values i sad two blocks)) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad < n)) (PreH24 : ((0 : Int) <= two)) (PreH25 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_82 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= l)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH17 : ((Znth l values (0 : Int)) = 1)) (PreH18 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH19 : (PairSavingsPrefix values n two)) (PreH20 : (CanonicalOneRunScanState values l i blocks)) (PreH21 : (JointPairBlockPrefix values l sad two blocks)) (PreH22 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad < n)) (PreH25 : ((0 : Int) <= two)) (PreH26 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_83 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= l)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (l = (0 : Int))) (PreH17 : ((Znth l values (0 : Int)) = 1)) (PreH18 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH19 : (PairSavingsPrefix values n two)) (PreH20 : (CanonicalOneRunScanState values l i blocks)) (PreH21 : (JointPairBlockPrefix values l sad two blocks)) (PreH22 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad < n)) (PreH25 : ((0 : Int) <= two)) (PreH26 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_84 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Int) (blocks)) = oc)) (PreH17 : (l = (0 : Int))) (PreH18 : ((Znth l values (0 : Int)) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH20 : (PairSavingsPrefix values n two)) (PreH21 : (CanonicalOneRunScanState values l i blocks)) (PreH22 : (JointPairBlockPrefix values l sad two blocks)) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_85 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Int) (blocks)) = oc)) (PreH17 : (l = (0 : Int))) (PreH18 : ((Znth l values (0 : Int)) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH20 : (PairSavingsPrefix values n two)) (PreH21 : (CanonicalOneRunScanState values l i blocks)) (PreH22 : (JointPairBlockPrefix values l sad two blocks)) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_86 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Int) (blocks)) = oc)) (PreH17 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH18 : ((Znth l values (0 : Int)) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH20 : (PairSavingsPrefix values n two)) (PreH21 : (CanonicalOneRunScanState values l i blocks)) (PreH22 : (JointPairBlockPrefix values l sad two blocks)) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_87 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Int) (blocks)) = oc)) (PreH17 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH18 : ((Znth l values (0 : Int)) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH20 : (PairSavingsPrefix values n two)) (PreH21 : (CanonicalOneRunScanState values l i blocks)) (PreH22 : (JointPairBlockPrefix values l sad two blocks)) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_88 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= l)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH17 : ((Znth l values (0 : Int)) = 1)) (PreH18 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH19 : (PairSavingsPrefix values n two)) (PreH20 : (CanonicalOneRunScanState values l i blocks)) (PreH21 : (JointPairBlockPrefix values l sad two blocks)) (PreH22 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad < n)) (PreH25 : ((0 : Int) <= two)) (PreH26 : ((2 * two) <= n)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_89 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= l)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (l = (0 : Int))) (PreH17 : ((Znth l values (0 : Int)) = 1)) (PreH18 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH19 : (PairSavingsPrefix values n two)) (PreH20 : (CanonicalOneRunScanState values l i blocks)) (PreH21 : (JointPairBlockPrefix values l sad two blocks)) (PreH22 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad < n)) (PreH25 : ((0 : Int) <= two)) (PreH26 : ((2 * two) <= n)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_90 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Int) (blocks)) = oc)) (PreH17 : (l = (0 : Int))) (PreH18 : ((Znth l values (0 : Int)) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH20 : (PairSavingsPrefix values n two)) (PreH21 : (CanonicalOneRunScanState values l i blocks)) (PreH22 : (JointPairBlockPrefix values l sad two blocks)) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_91 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Int) (blocks)) = oc)) (PreH17 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH18 : ((Znth l values (0 : Int)) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH20 : (PairSavingsPrefix values n two)) (PreH21 : (CanonicalOneRunScanState values l i blocks)) (PreH22 : (JointPairBlockPrefix values l sad two blocks)) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_92 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (l > (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Int) (blocks)) = oc)) (PreH17 : (l = (0 : Int))) (PreH18 : ((Znth l values (0 : Int)) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH20 : (PairSavingsPrefix values n two)) (PreH21 : (CanonicalOneRunScanState values l i blocks)) (PreH22 : (JointPairBlockPrefix values l sad two blocks)) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ False ”

noncomputable def solver_safety_wit_93 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (l > (0 : Int))) (PreH2 : ((Znth i values (0 : Int)) ≠ 1)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (AllOnePrefix values n allone)) (PreH11 : (ones ≠ (0 : Int))) (PreH12 : ((0 : Int) <= l)) (PreH13 : (l <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= oc)) (PreH16 : (oc <= l)) (PreH17 : (((@Zlength Int) (blocks)) = oc)) (PreH18 : (l = (0 : Int))) (PreH19 : ((Znth l values (0 : Int)) = 1)) (PreH20 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH21 : (PairSavingsPrefix values n two)) (PreH22 : (CanonicalOneRunScanState values l i blocks)) (PreH23 : (JointPairBlockPrefix values l sad two blocks)) (PreH24 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH25 : ((0 : Int) <= sad)) (PreH26 : (sad < n)) (PreH27 : ((0 : Int) <= two)) (PreH28 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ False ”

noncomputable def solver_safety_wit_94 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (l > (0 : Int))) (PreH3 : ((Znth i values (0 : Int)) ≠ 1)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= l)) (PreH14 : (l <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= oc)) (PreH17 : (oc <= l)) (PreH18 : (((@Zlength Int) (blocks)) = oc)) (PreH19 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH20 : ((Znth l values (0 : Int)) = 1)) (PreH21 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH22 : (PairSavingsPrefix values n two)) (PreH23 : (CanonicalOneRunScanState values l i blocks)) (PreH24 : (JointPairBlockPrefix values l sad two blocks)) (PreH25 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH26 : ((0 : Int) <= sad)) (PreH27 : (sad < n)) (PreH28 : ((0 : Int) <= two)) (PreH29 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ False ”

noncomputable def solver_safety_wit_95 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (l > (0 : Int))) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (AllOnePrefix values n allone)) (PreH11 : (ones ≠ (0 : Int))) (PreH12 : ((0 : Int) <= l)) (PreH13 : (l <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= oc)) (PreH16 : (oc <= l)) (PreH17 : (((@Zlength Int) (blocks)) = oc)) (PreH18 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH19 : ((Znth l values (0 : Int)) = 1)) (PreH20 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH21 : (PairSavingsPrefix values n two)) (PreH22 : (CanonicalOneRunScanState values l i blocks)) (PreH23 : (JointPairBlockPrefix values l sad two blocks)) (PreH24 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH25 : ((0 : Int) <= sad)) (PreH26 : (sad < n)) (PreH27 : ((0 : Int) <= two)) (PreH28 : ((2 * two) <= n)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ False ”

noncomputable def solver_safety_wit_96 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (l > (0 : Int))) (PreH3 : ((Znth i values (0 : Int)) ≠ 1)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= l)) (PreH14 : (l <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= oc)) (PreH17 : (oc <= l)) (PreH18 : (((@Zlength Int) (blocks)) = oc)) (PreH19 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH20 : ((Znth l values (0 : Int)) = 1)) (PreH21 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH22 : (PairSavingsPrefix values n two)) (PreH23 : (CanonicalOneRunScanState values l i blocks)) (PreH24 : (JointPairBlockPrefix values l sad two blocks)) (PreH25 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH26 : ((0 : Int) <= sad)) (PreH27 : (sad < n)) (PreH28 : ((0 : Int) <= two)) (PreH29 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((i - l) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - l)) ”

noncomputable def solver_safety_wit_97 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (l > (0 : Int))) (PreH3 : ((Znth i values (0 : Int)) ≠ 1)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= l)) (PreH14 : (l <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= oc)) (PreH17 : (oc <= l)) (PreH18 : (((@Zlength Int) (blocks)) = oc)) (PreH19 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH20 : ((Znth l values (0 : Int)) = 1)) (PreH21 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH22 : (PairSavingsPrefix values n two)) (PreH23 : (CanonicalOneRunScanState values l i blocks)) (PreH24 : (JointPairBlockPrefix values l sad two blocks)) (PreH25 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH26 : ((0 : Int) <= sad)) (PreH27 : (sad < n)) (PreH28 : ((0 : Int) <= two)) (PreH29 : ((2 * two) <= n)) ,
  (intArray.seg ones (0 : Int) (oc + 1) (blocks ++ ((i - l) :: (@List.nil Int))))
  ** (intArray.undef_seg ones (oc + 1) n)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
|--
  “ ((oc + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (oc + 1)) ”

noncomputable def solver_safety_wit_98 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (l > (0 : Int))) (PreH3 : ((Znth i values (0 : Int)) ≠ 1)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= l)) (PreH14 : (l <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= oc)) (PreH17 : (oc <= l)) (PreH18 : (((@Zlength Int) (blocks)) = oc)) (PreH19 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH20 : ((Znth l values (0 : Int)) = 1)) (PreH21 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH22 : (PairSavingsPrefix values n two)) (PreH23 : (CanonicalOneRunScanState values l i blocks)) (PreH24 : (JointPairBlockPrefix values l sad two blocks)) (PreH25 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH26 : ((0 : Int) <= sad)) (PreH27 : (sad < n)) (PreH28 : ((0 : Int) <= two)) (PreH29 : ((2 * two) <= n)) ,
  (intArray.seg ones (0 : Int) (oc + 1) (blocks ++ ((i - l) :: (@List.nil Int))))
  ** (intArray.undef_seg ones (oc + 1) n)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_99 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (k < two)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH14 : (PairSavingsPrefix values n two)) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH16 : (JointPairBlockPrefix values n sad two blocks)) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH19 : (ExamOptimizationSummary values sad two blocks)) (PreH20 : (OptimizationSafetyBounds sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  ((( &( "use" ) )) # Int |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((sad - (2 * k)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sad - (2 * k))) ”

noncomputable def solver_safety_wit_100 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (k < two)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH14 : (PairSavingsPrefix values n two)) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH16 : (JointPairBlockPrefix values n sad two blocks)) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH19 : (ExamOptimizationSummary values sad two blocks)) (PreH20 : (OptimizationSafetyBounds sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  ((( &( "use" ) )) # Int |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((2 * k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * k)) ”

noncomputable def solver_safety_wit_101 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (k < two)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH14 : (PairSavingsPrefix values n two)) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH16 : (JointPairBlockPrefix values n sad two blocks)) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH19 : (ExamOptimizationSummary values sad two blocks)) (PreH20 : (OptimizationSafetyBounds sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  ((( &( "use" ) )) # Int |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_102 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (k >= two)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH14 : (PairSavingsPrefix values n two)) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH16 : (JointPairBlockPrefix values n sad two blocks)) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH19 : (ExamOptimizationSummary values sad two blocks)) (PreH20 : (OptimizationSafetyBounds sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  ((( &( "use" ) )) # Int |-> (two))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((sad - (2 * two)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sad - (2 * two))) ”

noncomputable def solver_safety_wit_103 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (k >= two)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH14 : (PairSavingsPrefix values n two)) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH16 : (JointPairBlockPrefix values n sad two blocks)) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH19 : (ExamOptimizationSummary values sad two blocks)) (PreH20 : (OptimizationSafetyBounds sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  ((( &( "use" ) )) # Int |-> (two))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((2 * two) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * two)) ”

noncomputable def solver_safety_wit_104 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (k >= two)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH14 : (PairSavingsPrefix values n two)) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH16 : (JointPairBlockPrefix values n sad two blocks)) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH19 : (ExamOptimizationSummary values sad two blocks)) (PreH20 : (OptimizationSafetyBounds sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  ((( &( "use" ) )) # Int |-> (two))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_105 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (k < two)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH14 : (PairSavingsPrefix values n two)) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH16 : (JointPairBlockPrefix values n sad two blocks)) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH19 : (ExamOptimizationSummary values sad two blocks)) (PreH20 : (OptimizationSafetyBounds sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  ((( &( "use" ) )) # Int |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> ((sad - (2 * k))))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((k - k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k - k)) ”

noncomputable def solver_safety_wit_106 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (k >= two)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH14 : (PairSavingsPrefix values n two)) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH16 : (JointPairBlockPrefix values n sad two blocks)) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH19 : (ExamOptimizationSummary values sad two blocks)) (PreH20 : (OptimizationSafetyBounds sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  ((( &( "use" ) )) # Int |-> (two))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "sad" ) )) # Int |-> ((sad - (2 * two))))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((k - two) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k - two)) ”

noncomputable def solver_safety_wit_107 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (allone : Int) (ones : Int) (oc : Int) (two : Int) (sad : Int) (use : Int) (k_2 : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (allone = (0 : Int))) (PreH6 : (ones ≠ (0 : Int))) (PreH7 : ((0 : Int) <= oc)) (PreH8 : (oc <= n)) (PreH9 : (((@Zlength Int) (blocks)) = oc)) (PreH10 : (((@Zlength Int) (sorted)) = oc)) (PreH11 : (Permutation blocks sorted)) (PreH12 : (increasing sorted)) (PreH13 : (ExamOptimizationSummary values (sad + (2 * use)) two blocks)) (PreH14 : (OptimizationSafetyBounds (sad + (2 * use)) two blocks)) (PreH15 : (MinValue k two use)) (PreH16 : (k_2 = (k - use))) (PreH17 : (sad = ((sad + (2 * use)) - (2 * use)))) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= k_2)) (PreH21 : (k_2 <= n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_108 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))) ”
)

noncomputable def solver_safety_wit_108_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_108_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((INT_MIN) <= (k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))) ”

noncomputable def solver_safety_wit_109 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1))) ”
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1))) ”
)

noncomputable def solver_safety_wit_109_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1)) <= INT_MAX) ”

noncomputable def solver_safety_wit_109_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((INT_MIN) <= (sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1))) ”

noncomputable def solver_safety_wit_110 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ (((Znth (i - (0 : Int)) sorted (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_111 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_112 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> ((sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1))))
  ** ((( &( "k" ) )) # Int |-> ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_113 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> ((sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1))))
  ** ((( &( "k" ) )) # Int |-> ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_114 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : (k_2 > sad)) (PreH2 : (i >= oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> (sad))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((sad - sad) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sad - sad)) ”

noncomputable def solver_safety_wit_115 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : (k_2 > sad)) (PreH2 : ((Znth (i - (0 : Int)) sorted (0 : Int)) > k_2)) (PreH3 : (i < oc)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = (0 : Int))) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (((@Zlength Int) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted)) (PreH15 : (increasing sorted)) (PreH16 : (ExamOptimizationSummary values base_sad two blocks)) (PreH17 : (OptimizationSafetyBounds base_sad two blocks)) (PreH18 : (MinValue k two use)) (PreH19 : ((0 : Int) <= use)) (PreH20 : (use <= k)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= oc)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad <= n)) (PreH25 : ((0 : Int) <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> (sad))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((sad - sad) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sad - sad)) ”

noncomputable def solver_safety_wit_116 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : (k_2 <= sad)) (PreH2 : (i >= oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((sad - k_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sad - k_2)) ”

noncomputable def solver_safety_wit_117 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : (k_2 <= sad)) (PreH2 : ((Znth (i - (0 : Int)) sorted (0 : Int)) > k_2)) (PreH3 : (i < oc)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = (0 : Int))) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (((@Zlength Int) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted)) (PreH15 : (increasing sorted)) (PreH16 : (ExamOptimizationSummary values base_sad two blocks)) (PreH17 : (OptimizationSafetyBounds base_sad two blocks)) (PreH18 : (MinValue k two use)) (PreH19 : ((0 : Int) <= use)) (PreH20 : (use <= k)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= oc)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad <= n)) (PreH25 : ((0 : Int) <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((sad - k_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sad - k_2)) ”

noncomputable def solver_safety_wit_118 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : (k_2 > sad)) (PreH2 : (i >= oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "sad" ) )) # Int |-> ((sad - sad)))
  ** ((( &( "k" ) )) # Int |-> (sad))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_119 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : (k_2 > sad)) (PreH2 : ((Znth (i - (0 : Int)) sorted (0 : Int)) > k_2)) (PreH3 : (i < oc)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = (0 : Int))) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (((@Zlength Int) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted)) (PreH15 : (increasing sorted)) (PreH16 : (ExamOptimizationSummary values base_sad two blocks)) (PreH17 : (OptimizationSafetyBounds base_sad two blocks)) (PreH18 : (MinValue k two use)) (PreH19 : ((0 : Int) <= use)) (PreH20 : (use <= k)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= oc)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad <= n)) (PreH25 : ((0 : Int) <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "sad" ) )) # Int |-> ((sad - sad)))
  ** ((( &( "k" ) )) # Int |-> (sad))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_120 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : (k_2 <= sad)) (PreH2 : (i >= oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "sad" ) )) # Int |-> ((sad - k_2)))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_121 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : (k_2 <= sad)) (PreH2 : ((Znth (i - (0 : Int)) sorted (0 : Int)) > k_2)) (PreH3 : (i < oc)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = (0 : Int))) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (((@Zlength Int) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted)) (PreH15 : (increasing sorted)) (PreH16 : (ExamOptimizationSummary values base_sad two blocks)) (PreH17 : (OptimizationSafetyBounds base_sad two blocks)) (PreH18 : (MinValue k two use)) (PreH19 : ((0 : Int) <= use)) (PreH20 : (use <= k)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= oc)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad <= n)) (PreH25 : ((0 : Int) <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "sad" ) )) # Int |-> ((sad - k_2)))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_122 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - sad) < (0 : Int))) (PreH2 : (k_2 > sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = (0 : Int))) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (((@Zlength Int) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted)) (PreH15 : (increasing sorted)) (PreH16 : (ExamOptimizationSummary values base_sad two blocks)) (PreH17 : (OptimizationSafetyBounds base_sad two blocks)) (PreH18 : (MinValue k two use)) (PreH19 : ((0 : Int) <= use)) (PreH20 : (use <= k)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= oc)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad <= n)) (PreH25 : ((0 : Int) <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "sad" ) )) # Int |-> ((sad - sad)))
  ** ((( &( "k" ) )) # Int |-> (sad))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted)
  ** (intArray.undef_seg ones oc n)
|--
  “ False ”

noncomputable def solver_safety_wit_123 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - sad) < (0 : Int))) (PreH2 : (k_2 > sad)) (PreH3 : ((Znth (i - (0 : Int)) sorted (0 : Int)) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = (0 : Int))) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Int) (blocks)) = oc)) (PreH14 : (((@Zlength Int) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted)) (PreH16 : (increasing sorted)) (PreH17 : (ExamOptimizationSummary values base_sad two blocks)) (PreH18 : (OptimizationSafetyBounds base_sad two blocks)) (PreH19 : (MinValue k two use)) (PreH20 : ((0 : Int) <= use)) (PreH21 : (use <= k)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= oc)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad <= n)) (PreH26 : ((0 : Int) <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "sad" ) )) # Int |-> ((sad - sad)))
  ** ((( &( "k" ) )) # Int |-> (sad))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ False ”

noncomputable def solver_safety_wit_124 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - k_2) < (0 : Int))) (PreH2 : (k_2 <= sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = (0 : Int))) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (((@Zlength Int) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted)) (PreH15 : (increasing sorted)) (PreH16 : (ExamOptimizationSummary values base_sad two blocks)) (PreH17 : (OptimizationSafetyBounds base_sad two blocks)) (PreH18 : (MinValue k two use)) (PreH19 : ((0 : Int) <= use)) (PreH20 : (use <= k)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= oc)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad <= n)) (PreH25 : ((0 : Int) <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "sad" ) )) # Int |-> ((sad - k_2)))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted)
  ** (intArray.undef_seg ones oc n)
|--
  “ False ”

noncomputable def solver_safety_wit_125 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - k_2) < (0 : Int))) (PreH2 : (k_2 <= sad)) (PreH3 : ((Znth (i - (0 : Int)) sorted (0 : Int)) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = (0 : Int))) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Int) (blocks)) = oc)) (PreH14 : (((@Zlength Int) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted)) (PreH16 : (increasing sorted)) (PreH17 : (ExamOptimizationSummary values base_sad two blocks)) (PreH18 : (OptimizationSafetyBounds base_sad two blocks)) (PreH19 : (MinValue k two use)) (PreH20 : ((0 : Int) <= use)) (PreH21 : (use <= k)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= oc)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad <= n)) (PreH26 : ((0 : Int) <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "sad" ) )) # Int |-> ((sad - k_2)))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ False ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ (AllOnePrefix values (0 : Int) 1) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  TT && emp 
|--
  “ (AllOnePrefix values (0 : Int) 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  (AllOnePrefix values (0 : Int) 1)

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) ,
  (int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (AllOnePrefix values (i + 1) (0 : Int)) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (i : Int) (allone : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) ,
  TT && emp 
|--
  “ (AllOnePrefix values (i + 1) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (i : Int) (allone : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) ,
  (AllOnePrefix values (i + 1) (0 : Int))

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) ,
  (int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= allone) ” &&
  “ (allone <= 1) ” &&
  “ (AllOnePrefix values (i + 1) allone) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (i : Int) (allone : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) ,
  TT && emp 
|--
  “ (AllOnePrefix values (i + 1) allone) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (i : Int) (allone : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) ,
  (AllOnePrefix values (i + 1) allone)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone)) (PreH12 : (allone = (0 : Int))) ,
  (int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (0 : Int) (0 : Int)) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone)) (PreH12 : (allone = (0 : Int))) ,
  TT && emp 
|--
  “ (CoprimeEdgePrefixCount values (0 : Int) (0 : Int)) ” &&
  “ (AllOnePrefix values n (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone)) (PreH12 : (allone = (0 : Int))) ,
  (CoprimeEdgePrefixCount values (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone)) (PreH12 : (allone = (0 : Int))) ,
  (AllOnePrefix values n (0 : Int))

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (two = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : ((0 : Int) <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad)) ,
  (int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (two = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((0 : Int) <= (sad + 1)) ” &&
  “ ((sad + 1) <= (i + 1)) ” &&
  “ (CoprimeEdgePrefixCount values (i + 1) (sad + 1)) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (two = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : ((0 : Int) <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad)) ,
  TT && emp 
|--
  “ (CoprimeEdgePrefixCount values (i + 1) (sad + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (two = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : ((0 : Int) <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad)) ,
  (CoprimeEdgePrefixCount values (i + 1) (sad + 1))

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (two = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : ((0 : Int) <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad)) ,
  (int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (two = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad <= (i + 1)) ” &&
  “ (CoprimeEdgePrefixCount values (i + 1) sad) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (two = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : ((0 : Int) <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad)) ,
  TT && emp 
|--
  “ (CoprimeEdgePrefixCount values (i + 1) sad) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (two = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : ((0 : Int) <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad)) ,
  (CoprimeEdgePrefixCount values (i + 1) sad)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (two = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : ((0 : Int) <= sad)) (PreH13 : (sad <= i)) (PreH14 : (CoprimeEdgePrefixCount values i sad)) ,
  ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** (int64Array.full a n values)
|--
  (EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_2) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_2 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values))
  ||
  (EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_3) ” &&
  “ ((Znth i_3 values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_3 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values))
  ||
  (“ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ” &&
  “ (PairSavingsPrefix values n two) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values))
  ||
  (EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_4) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (PairSavingsPrefix values i_4 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (int64Array.full a n values))

noncomputable def solver_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : ((Znth (i - 1) values (0 : Int)) = 1)) (PreH18 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
|--
  EX scan_savings : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ (PairRunSuffix values (i + 1) (0 : Int)) ” &&
  “ (scan_savings = (two + (Z.quot (0 : Int) 2))) ” &&
  “ (PairSavingsScan values (i + 1) two (0 : Int) scan_savings) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : ((Znth (i - 1) values (0 : Int)) = 1)) (PreH18 : (PairSavingsPrefix values i two)) ,
  TT && emp 
|--
  “ (PairSavingsScan values (i + 1) two (0 : Int) (two + (Z.quot (0 : Int) 2))) ” &&
  “ (PairRunSuffix values (i + 1) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : ((Znth (i - 1) values (0 : Int)) = 1)) (PreH18 : (PairSavingsPrefix values i two)) ,
  (PairSavingsScan values (i + 1) two (0 : Int) (two + (Z.quot (0 : Int) 2)))

noncomputable def solver_entail_wit_6_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : ((Znth (i - 1) values (0 : Int)) = 1)) (PreH18 : (PairSavingsPrefix values i two)) ,
  (PairRunSuffix values (i + 1) (0 : Int))

noncomputable def solver_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : (i = (0 : Int))) (PreH18 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
|--
  EX scan_savings : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ (PairRunSuffix values (i + 1) (0 : Int)) ” &&
  “ (scan_savings = (two + (Z.quot (0 : Int) 2))) ” &&
  “ (PairSavingsScan values (i + 1) two (0 : Int) scan_savings) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : (i = (0 : Int))) (PreH18 : (PairSavingsPrefix values i two)) ,
  TT && emp 
|--
  “ (PairSavingsScan values ((0 : Int) + 1) two (0 : Int) (two + (Z.quot (0 : Int) 2))) ” &&
  “ (PairRunSuffix values ((0 : Int) + 1) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : (i = (0 : Int))) (PreH18 : (PairSavingsPrefix values i two)) ,
  (PairSavingsScan values ((0 : Int) + 1) two (0 : Int) (two + (Z.quot (0 : Int) 2)))

noncomputable def solver_entail_wit_6_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : (i = (0 : Int))) (PreH18 : (PairSavingsPrefix values i two)) ,
  (PairRunSuffix values ((0 : Int) + 1) (0 : Int))

noncomputable def solver_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
|--
  EX scan_savings_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((0 : Int) <= (run + 1)) ” &&
  “ ((run + 1) <= ((i + 1) + 1)) ” &&
  “ (PairRunSuffix values ((i + 1) + 1) (run + 1)) ” &&
  “ (scan_savings_2 = (two + (Z.quot (run + 1) 2))) ” &&
  “ (PairSavingsScan values ((i + 1) + 1) two (run + 1) scan_savings_2) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  TT && emp 
|--
  “ (PairSavingsScan values ((i + 1) + 1) two (run + 1) (two + (Z.quot (run + 1) 2))) ” &&
  “ (PairRunSuffix values ((i + 1) + 1) (run + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (PairSavingsScan values ((i + 1) + 1) two (run + 1) (two + (Z.quot (run + 1) 2)))

noncomputable def solver_entail_wit_7_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (PairRunSuffix values ((i + 1) + 1) (run + 1))

noncomputable def solver_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
|--
  EX scan_savings_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < n) ” &&
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((i + 1) + 1)) ” &&
  “ (PairRunSuffix values ((i + 1) + 1) (0 : Int)) ” &&
  “ (scan_savings_2 = ((two + (Z.quot run 2)) + (Z.quot (0 : Int) 2))) ” &&
  “ (PairSavingsScan values ((i + 1) + 1) (two + (Z.quot run 2)) (0 : Int) scan_savings_2) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  TT && emp 
|--
  “ (PairSavingsScan values ((i + 1) + 1) (two + (Z.quot run 2)) (0 : Int) ((two + (Z.quot run 2)) + (Z.quot (0 : Int) 2))) ” &&
  “ (PairRunSuffix values ((i + 1) + 1) (0 : Int)) ” &&
  “ ((0 : Int) <= (two + (Z.quot run 2))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (PairSavingsScan values ((i + 1) + 1) (two + (Z.quot run 2)) (0 : Int) ((two + (Z.quot run 2)) + (Z.quot (0 : Int) 2)))

noncomputable def solver_entail_wit_7_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (PairRunSuffix values ((i + 1) + 1) (0 : Int))

noncomputable def solver_entail_wit_7_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (GcdResult (Znth i values (0 : Int)) (Znth (i + 1) values (0 : Int)) retval)) (PreH3 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : ((0 : Int) <= sad)) (PreH14 : (sad < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= two)) (PreH18 : ((0 : Int) <= run)) (PreH19 : (run <= (i + 1))) (PreH20 : (PairRunSuffix values (i + 1) run)) (PreH21 : (scan_savings = (two + (Z.quot run 2)))) (PreH22 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  ((0 : Int) <= (two + (Z.quot run 2)))

noncomputable def solver_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((0 : Int) <= run)) (PreH16 : (run <= (i + 1))) (PreH17 : (PairRunSuffix values (i + 1) run)) (PreH18 : (scan_savings = (two + (Z.quot run 2)))) (PreH19 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** (int64Array.full a n values)
|--
  (EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= i_2) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_2 (two + (Z.quot run 2))) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values))
  ||
  (EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= i_3) ” &&
  “ ((Znth i_3 values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_3 (two + (Z.quot run 2))) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values))
  ||
  (“ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= n) ” &&
  “ (PairSavingsPrefix values n (two + (Z.quot run 2))) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values))
  ||
  (EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= i_4) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (PairSavingsPrefix values i_4 (two + (Z.quot run 2))) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (int64Array.full a n values))

noncomputable def solver_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((Znth (i + 1) values (0 : Int)) = 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((0 : Int) <= run)) (PreH17 : (run <= (i + 1))) (PreH18 : (PairRunSuffix values (i + 1) run)) (PreH19 : (scan_savings = (two + (Z.quot run 2)))) (PreH20 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
|--
  (EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= i_2) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_2 (two + (Z.quot run 2))) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values))
  ||
  (EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= i_3) ” &&
  “ ((Znth i_3 values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_3 (two + (Z.quot run 2))) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values))
  ||
  (“ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= n) ” &&
  “ (PairSavingsPrefix values n (two + (Z.quot run 2))) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values))
  ||
  (EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= i_4) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (PairSavingsPrefix values i_4 (two + (Z.quot run 2))) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (int64Array.full a n values))

noncomputable def solver_entail_wit_8_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : ((Znth (i - 1) values (0 : Int)) = 1)) (PreH18 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
|--
  (EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_2) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_2 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values))
  ||
  (EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_3) ” &&
  “ ((Znth i_3 values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_3 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values))
  ||
  (“ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ” &&
  “ (PairSavingsPrefix values n two) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values))
  ||
  (EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_4) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (PairSavingsPrefix values i_4 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (int64Array.full a n values))

noncomputable def solver_entail_wit_8_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : ((Znth i values (0 : Int)) = 1)) (PreH18 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
|--
  (EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_2) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_2 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values))
  ||
  (EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_3) ” &&
  “ ((Znth i_3 values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_3 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values))
  ||
  (“ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ” &&
  “ (PairSavingsPrefix values n two) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values))
  ||
  (EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_4) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (PairSavingsPrefix values i_4 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (int64Array.full a n values))

noncomputable def solver_entail_wit_8_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((2 * two) <= i)) (PreH17 : (i = (0 : Int))) (PreH18 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
|--
  (EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_2) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_2 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values))
  ||
  (EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_3) ” &&
  “ ((Znth i_3 values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_3 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values))
  ||
  (“ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ” &&
  “ (PairSavingsPrefix values n two) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values))
  ||
  (EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_4) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (PairSavingsPrefix values i_4 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (int64Array.full a n values))

noncomputable def solver_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : ((Znth (i - 1) values (0 : Int)) = 1)) (PreH17 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int)) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : ((Znth (i - 1) values (0 : Int)) = 1)) (PreH17 : (PairSavingsPrefix values i two)) ,
  TT && emp 
|--
  “ (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int)) ” &&
  “ (PairSavingsPrefix values n two) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : ((Znth (i - 1) values (0 : Int)) = 1)) (PreH17 : (PairSavingsPrefix values i two)) ,
  (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int))

noncomputable def solver_entail_wit_9_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : ((Znth (i - 1) values (0 : Int)) = 1)) (PreH17 : (PairSavingsPrefix values i two)) ,
  (PairSavingsPrefix values n two)

noncomputable def solver_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : ((Znth i values (0 : Int)) = 1)) (PreH17 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int)) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : ((Znth i values (0 : Int)) = 1)) (PreH17 : (PairSavingsPrefix values i two)) ,
  TT && emp 
|--
  “ (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int)) ” &&
  “ (PairSavingsPrefix values n two) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : ((Znth i values (0 : Int)) = 1)) (PreH17 : (PairSavingsPrefix values i two)) ,
  (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int))

noncomputable def solver_entail_wit_9_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : ((Znth i values (0 : Int)) = 1)) (PreH17 : (PairSavingsPrefix values i two)) ,
  (PairSavingsPrefix values n two)

noncomputable def solver_entail_wit_9_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= n)) (PreH16 : (PairSavingsPrefix values n two)) ,
  (int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int)) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= n)) (PreH16 : (PairSavingsPrefix values n two)) ,
  TT && emp 
|--
  “ (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (allone : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= n)) (PreH16 : (PairSavingsPrefix values n two)) ,
  (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int))

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (two : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : (PairSavingsPrefix values n two)) (PreH11 : (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int))) (PreH12 : ((0 : Int) <= sad)) (PreH13 : (sad < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= n)) ,
  ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** (intArray.undef_full retval n)
  ** (int64Array.full a n values)
|--
  (EX blocks : (List Int), EX i : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (((@Zlength Int) (blocks)) = (0 : Int)) ” &&
  “ ((Znth (i - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i blocks) ” &&
  “ (JointPairBlockPrefix values i sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (intArray.seg retval (0 : Int) (0 : Int) blocks)
  ** (intArray.undef_seg retval (0 : Int) n))
  ||
  (EX blocks : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (((@Zlength Int) (blocks)) = (0 : Int)) ” &&
  “ ((Znth i_2 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values)
  ** (intArray.seg retval (0 : Int) (0 : Int) blocks)
  ** (intArray.undef_seg retval (0 : Int) n))
  ||
  (EX blocks : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (blocks)) = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks) ” &&
  “ (JointPairBlockPrefix values n sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values)
  ** (intArray.seg retval (0 : Int) (0 : Int) blocks)
  ** (intArray.undef_seg retval (0 : Int) n))
  ||
  (EX blocks : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (((@Zlength Int) (blocks)) = (0 : Int)) ” &&
  “ (i_3 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values)
  ** (intArray.seg retval (0 : Int) (0 : Int) blocks)
  ** (intArray.undef_seg retval (0 : Int) n))

noncomputable def solver_entail_wit_11_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : ((Znth (i - 1) values (0 : Int)) ≠ 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH18 : (PairSavingsPrefix values n two)) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH20 : (JointPairBlockPrefix values i sad two blocks)) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad < n)) (PreH24 : ((0 : Int) <= two)) (PreH25 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((Znth i values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values i i blocks_2) ” &&
  “ (JointPairBlockPrefix values i sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i - 1) values (0 : Int)) ≠ 1) ” &&
  “ ((Znth i values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values i i blocks_2) ” &&
  “ (JointPairBlockPrefix values i sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))

noncomputable def solver_entail_wit_11_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (i = (0 : Int))) (PreH17 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH18 : (PairSavingsPrefix values n two)) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH20 : (JointPairBlockPrefix values i sad two blocks)) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad < n)) (PreH24 : ((0 : Int) <= two)) (PreH25 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((Znth i values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values i i blocks_2) ” &&
  “ (JointPairBlockPrefix values i sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i - 1) values (0 : Int)) ≠ 1) ” &&
  “ ((Znth i values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values i i blocks_2) ” &&
  “ (JointPairBlockPrefix values i sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))

noncomputable def solver_entail_wit_12_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Int) (blocks)) = oc)) (PreH17 : (l = (0 : Int))) (PreH18 : ((Znth l values (0 : Int)) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH20 : (PairSavingsPrefix values n two)) (PreH21 : (CanonicalOneRunScanState values l i blocks)) (PreH22 : (JointPairBlockPrefix values l sad two blocks)) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= l) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (l = (0 : Int)) ” &&
  “ ((Znth l values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values l (i + 1) blocks_2) ” &&
  “ (JointPairBlockPrefix values l sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= l) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (l - 1) values (0 : Int)) ≠ 1) ” &&
  “ ((Znth l values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values l (i + 1) blocks_2) ” &&
  “ (JointPairBlockPrefix values l sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))

noncomputable def solver_entail_wit_12_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Int) (blocks)) = oc)) (PreH17 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH18 : ((Znth l values (0 : Int)) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH20 : (PairSavingsPrefix values n two)) (PreH21 : (CanonicalOneRunScanState values l i blocks)) (PreH22 : (JointPairBlockPrefix values l sad two blocks)) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= l) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (l = (0 : Int)) ” &&
  “ ((Znth l values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values l (i + 1) blocks_2) ” &&
  “ (JointPairBlockPrefix values l sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= l) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (l - 1) values (0 : Int)) ≠ 1) ” &&
  “ ((Znth l values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values l (i + 1) blocks_2) ” &&
  “ (JointPairBlockPrefix values l sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))

noncomputable def solver_entail_wit_13_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (l > (0 : Int))) (PreH3 : ((Znth i values (0 : Int)) ≠ 1)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= l)) (PreH14 : (l <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= oc)) (PreH17 : (oc <= l)) (PreH18 : (((@Zlength Int) (blocks)) = oc)) (PreH19 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH20 : ((Znth l values (0 : Int)) = 1)) (PreH21 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH22 : (PairSavingsPrefix values n two)) (PreH23 : (CanonicalOneRunScanState values l i blocks)) (PreH24 : (JointPairBlockPrefix values l sad two blocks)) (PreH25 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH26 : ((0 : Int) <= sad)) (PreH27 : (sad < n)) (PreH28 : ((0 : Int) <= two)) (PreH29 : ((2 * two) <= n)) ,
  (intArray.seg ones (0 : Int) (oc + 1) (blocks ++ ((i - l) :: (@List.nil Int))))
  ** (intArray.undef_seg ones (oc + 1) n)
  ** (int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= (oc + 1)) ” &&
  “ ((oc + 1) <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = (oc + 1)) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) (oc + 1) blocks_2)
  ** (intArray.undef_seg ones (oc + 1) n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= (oc + 1)) ” &&
  “ ((oc + 1) <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = (oc + 1)) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) (oc + 1) blocks_2)
  ** (intArray.undef_seg ones (oc + 1) n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= (oc + 1)) ” &&
  “ ((oc + 1) <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = (oc + 1)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) (oc + 1) blocks_2)
  ** (intArray.undef_seg ones (oc + 1) n))

noncomputable def solver_entail_wit_13_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (l <= (0 : Int))) (PreH2 : ((Znth i values (0 : Int)) ≠ 1)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (AllOnePrefix values n allone)) (PreH11 : (ones ≠ (0 : Int))) (PreH12 : ((0 : Int) <= l)) (PreH13 : (l <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= oc)) (PreH16 : (oc <= l)) (PreH17 : (((@Zlength Int) (blocks)) = oc)) (PreH18 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH19 : ((Znth l values (0 : Int)) = 1)) (PreH20 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH21 : (PairSavingsPrefix values n two)) (PreH22 : (CanonicalOneRunScanState values l i blocks)) (PreH23 : (JointPairBlockPrefix values l sad two blocks)) (PreH24 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH25 : ((0 : Int) <= sad)) (PreH26 : (sad < n)) (PreH27 : ((0 : Int) <= two)) (PreH28 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_4) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_4 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))

noncomputable def solver_entail_wit_13_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (l <= (0 : Int))) (PreH2 : ((Znth i values (0 : Int)) ≠ 1)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (AllOnePrefix values n allone)) (PreH11 : (ones ≠ (0 : Int))) (PreH12 : ((0 : Int) <= l)) (PreH13 : (l <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= oc)) (PreH16 : (oc <= l)) (PreH17 : (((@Zlength Int) (blocks)) = oc)) (PreH18 : (l = (0 : Int))) (PreH19 : ((Znth l values (0 : Int)) = 1)) (PreH20 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH21 : (PairSavingsPrefix values n two)) (PreH22 : (CanonicalOneRunScanState values l i blocks)) (PreH23 : (JointPairBlockPrefix values l sad two blocks)) (PreH24 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH25 : ((0 : Int) <= sad)) (PreH26 : (sad < n)) (PreH27 : ((0 : Int) <= two)) (PreH28 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))

noncomputable def solver_entail_wit_13_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (l <= (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Int) (blocks)) = oc)) (PreH17 : (l = (0 : Int))) (PreH18 : ((Znth l values (0 : Int)) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH20 : (PairSavingsPrefix values n two)) (PreH21 : (CanonicalOneRunScanState values l i blocks)) (PreH22 : (JointPairBlockPrefix values l sad two blocks)) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_4) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_4 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))

noncomputable def solver_entail_wit_13_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (l <= (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Int) (blocks)) = oc)) (PreH17 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH18 : ((Znth l values (0 : Int)) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH20 : (PairSavingsPrefix values n two)) (PreH21 : (CanonicalOneRunScanState values l i blocks)) (PreH22 : (JointPairBlockPrefix values l sad two blocks)) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_4) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_4 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))

noncomputable def solver_entail_wit_13_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (l > (0 : Int))) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (allone = (0 : Int))) (PreH10 : (AllOnePrefix values n allone)) (PreH11 : (ones ≠ (0 : Int))) (PreH12 : ((0 : Int) <= l)) (PreH13 : (l <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= oc)) (PreH16 : (oc <= l)) (PreH17 : (((@Zlength Int) (blocks)) = oc)) (PreH18 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH19 : ((Znth l values (0 : Int)) = 1)) (PreH20 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH21 : (PairSavingsPrefix values n two)) (PreH22 : (CanonicalOneRunScanState values l i blocks)) (PreH23 : (JointPairBlockPrefix values l sad two blocks)) (PreH24 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH25 : ((0 : Int) <= sad)) (PreH26 : (sad < n)) (PreH27 : ((0 : Int) <= two)) (PreH28 : ((2 * two) <= n)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_4) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_4 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))

noncomputable def solver_entail_wit_13_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : ((Znth (i - 1) values (0 : Int)) ≠ 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH18 : (PairSavingsPrefix values n two)) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH20 : (JointPairBlockPrefix values i sad two blocks)) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad < n)) (PreH24 : ((0 : Int) <= two)) (PreH25 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_4) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_4 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))

noncomputable def solver_entail_wit_13_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : ((Znth i values (0 : Int)) ≠ 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH18 : (PairSavingsPrefix values n two)) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH20 : (JointPairBlockPrefix values i sad two blocks)) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad < n)) (PreH24 : ((0 : Int) <= two)) (PreH25 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_4) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_4 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))

noncomputable def solver_entail_wit_13_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) ≠ 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (i = (0 : Int))) (PreH17 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH18 : (PairSavingsPrefix values n two)) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH20 : (JointPairBlockPrefix values i sad two blocks)) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad < n)) (PreH24 : ((0 : Int) <= two)) (PreH25 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_4) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_4 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n))

noncomputable def solver_entail_wit_14_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth (i - 1) values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ (ExamJointOptimizationCertificate values sad two blocks_2) ” &&
  “ (ExamOptimizationSummary values sad two blocks_2) ” &&
  “ (OptimizationSafetyBounds sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth (i - 1) values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  TT && emp 
|--
  “ (OptimizationSafetyBounds sad two blocks) ” &&
  “ (ExamOptimizationSummary values sad two blocks) ” &&
  “ (ExamJointOptimizationCertificate values sad two blocks) ” &&
  “ (JointPairBlockPrefix values n sad two blocks) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth (i - 1) values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (OptimizationSafetyBounds sad two blocks)

noncomputable def solver_entail_wit_14_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth (i - 1) values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (ExamOptimizationSummary values sad two blocks)

noncomputable def solver_entail_wit_14_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth (i - 1) values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (ExamJointOptimizationCertificate values sad two blocks)

noncomputable def solver_entail_wit_14_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth (i - 1) values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (JointPairBlockPrefix values n sad two blocks)

noncomputable def solver_entail_wit_14_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth (i - 1) values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (CanonicalInteriorOneRunPrefix values n blocks)

noncomputable def solver_entail_wit_14_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth i values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ (ExamJointOptimizationCertificate values sad two blocks_2) ” &&
  “ (ExamOptimizationSummary values sad two blocks_2) ” &&
  “ (OptimizationSafetyBounds sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth i values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  TT && emp 
|--
  “ (OptimizationSafetyBounds sad two blocks) ” &&
  “ (ExamOptimizationSummary values sad two blocks) ” &&
  “ (ExamJointOptimizationCertificate values sad two blocks) ” &&
  “ (JointPairBlockPrefix values n sad two blocks) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth i values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (OptimizationSafetyBounds sad two blocks)

noncomputable def solver_entail_wit_14_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth i values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (ExamOptimizationSummary values sad two blocks)

noncomputable def solver_entail_wit_14_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth i values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (ExamJointOptimizationCertificate values sad two blocks)

noncomputable def solver_entail_wit_14_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth i values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (JointPairBlockPrefix values n sad two blocks)

noncomputable def solver_entail_wit_14_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth i values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (CanonicalInteriorOneRunPrefix values n blocks)

noncomputable def solver_entail_wit_14_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= n)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH16 : (PairSavingsPrefix values n two)) (PreH17 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH18 : (JointPairBlockPrefix values n sad two blocks)) (PreH19 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH20 : ((0 : Int) <= sad)) (PreH21 : (sad < n)) (PreH22 : ((0 : Int) <= two)) (PreH23 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ (ExamJointOptimizationCertificate values sad two blocks_2) ” &&
  “ (ExamOptimizationSummary values sad two blocks_2) ” &&
  “ (OptimizationSafetyBounds sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= n)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH16 : (PairSavingsPrefix values n two)) (PreH17 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH18 : (JointPairBlockPrefix values n sad two blocks)) (PreH19 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH20 : ((0 : Int) <= sad)) (PreH21 : (sad < n)) (PreH22 : ((0 : Int) <= two)) (PreH23 : ((2 * two) <= n)) ,
  TT && emp 
|--
  “ (OptimizationSafetyBounds sad two blocks) ” &&
  “ (ExamOptimizationSummary values sad two blocks) ” &&
  “ (ExamJointOptimizationCertificate values sad two blocks) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= n)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH16 : (PairSavingsPrefix values n two)) (PreH17 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH18 : (JointPairBlockPrefix values n sad two blocks)) (PreH19 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH20 : ((0 : Int) <= sad)) (PreH21 : (sad < n)) (PreH22 : ((0 : Int) <= two)) (PreH23 : ((2 * two) <= n)) ,
  (OptimizationSafetyBounds sad two blocks)

noncomputable def solver_entail_wit_14_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= n)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH16 : (PairSavingsPrefix values n two)) (PreH17 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH18 : (JointPairBlockPrefix values n sad two blocks)) (PreH19 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH20 : ((0 : Int) <= sad)) (PreH21 : (sad < n)) (PreH22 : ((0 : Int) <= two)) (PreH23 : ((2 * two) <= n)) ,
  (ExamOptimizationSummary values sad two blocks)

noncomputable def solver_entail_wit_14_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= n)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH16 : (PairSavingsPrefix values n two)) (PreH17 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH18 : (JointPairBlockPrefix values n sad two blocks)) (PreH19 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH20 : ((0 : Int) <= sad)) (PreH21 : (sad < n)) (PreH22 : ((0 : Int) <= two)) (PreH23 : ((2 * two) <= n)) ,
  (ExamJointOptimizationCertificate values sad two blocks)

noncomputable def solver_entail_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH6 : (allone = (0 : Int))) (PreH7 : (AllOnePrefix values n allone)) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH13 : (PairSavingsPrefix values n two)) (PreH14 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH15 : (JointPairBlockPrefix values n sad two blocks)) (PreH16 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH17 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH18 : (ExamOptimizationSummary values sad two blocks)) (PreH19 : (OptimizationSafetyBounds sad two blocks)) (PreH20 : ((0 : Int) <= sad)) (PreH21 : (sad < n)) (PreH22 : ((0 : Int) <= two)) (PreH23 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ (ExamJointOptimizationCertificate values sad two blocks_2) ” &&
  “ (ExamOptimizationSummary values sad two blocks_2) ” &&
  “ (OptimizationSafetyBounds sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks_2)
  ** (intArray.undef_seg ones oc n)

noncomputable def solver_entail_wit_16_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation blocks sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = oc)) (PreH4 : (k < two)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH19 : (JointPairBlockPrefix values n sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH22 : (ExamOptimizationSummary values sad two blocks)) (PreH23 : (OptimizationSafetyBounds sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
(  (intArray.seg ones (0 : Int) oc sorted)
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n) &&
(naive_C_Rules.func_ptr_spec ( &( "cmpi" ) ) (fun F =>
ALL x : Int,
ALL y : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((A, B) : Int × Int) =>
  (“ ((0 : Int) <= x) ” &&
  “ (x <= 100000) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= 100000) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y))))
(fun ((A, B) : Int × Int) (retval : Int) =>
  (“ (retval = (x - y)) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y)))) F)))
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values ((sad - (2 * k)) + (2 * k)) two blocks_2) ” &&
  “ (OptimizationSafetyBounds ((sad - (2 * k)) + (2 * k)) two blocks_2) ” &&
  “ (MinValue k two k) ” &&
  “ ((k - k) = (k - k)) ” &&
  “ ((sad - (2 * k)) = (((sad - (2 * k)) + (2 * k)) - (2 * k))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= k) ” &&
  “ ((0 : Int) <= (k - k)) ” &&
  “ ((k - k) <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted_2)
  ** (intArray.undef_seg ones oc n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation blocks sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = oc)) (PreH4 : (k < two)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH19 : (JointPairBlockPrefix values n sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH22 : (ExamOptimizationSummary values sad two blocks)) (PreH23 : (OptimizationSafetyBounds sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmpi" ) ) (fun F =>
ALL x : Int,
ALL y : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((A, B) : Int × Int) =>
  (“ ((0 : Int) <= x) ” &&
  “ (x <= 100000) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= 100000) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y))))
(fun ((A, B) : Int × Int) (retval : Int) =>
  (“ (retval = (x - y)) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y)))) F)))
|--
  “ (MinValue k two k) ” &&
  “ (OptimizationSafetyBounds ((sad - (2 * k)) + (2 * k)) two sorted) ” &&
  “ (ExamOptimizationSummary values ((sad - (2 * k)) + (2 * k)) two sorted) ” &&
  “ (Permutation sorted sorted) ”
  &&  emp
)

noncomputable def solver_entail_wit_16_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation blocks sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = oc)) (PreH4 : (k < two)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH19 : (JointPairBlockPrefix values n sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH22 : (ExamOptimizationSummary values sad two blocks)) (PreH23 : (OptimizationSafetyBounds sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (MinValue k two k)

noncomputable def solver_entail_wit_16_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation blocks sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = oc)) (PreH4 : (k < two)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH19 : (JointPairBlockPrefix values n sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH22 : (ExamOptimizationSummary values sad two blocks)) (PreH23 : (OptimizationSafetyBounds sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (OptimizationSafetyBounds ((sad - (2 * k)) + (2 * k)) two sorted)

noncomputable def solver_entail_wit_16_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation blocks sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = oc)) (PreH4 : (k < two)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH19 : (JointPairBlockPrefix values n sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH22 : (ExamOptimizationSummary values sad two blocks)) (PreH23 : (OptimizationSafetyBounds sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (ExamOptimizationSummary values ((sad - (2 * k)) + (2 * k)) two sorted)

noncomputable def solver_entail_wit_16_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation blocks sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = oc)) (PreH4 : (k < two)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH19 : (JointPairBlockPrefix values n sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH22 : (ExamOptimizationSummary values sad two blocks)) (PreH23 : (OptimizationSafetyBounds sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (Permutation sorted sorted)

noncomputable def solver_entail_wit_16_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation blocks sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = oc)) (PreH4 : (k >= two)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH19 : (JointPairBlockPrefix values n sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH22 : (ExamOptimizationSummary values sad two blocks)) (PreH23 : (OptimizationSafetyBounds sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
(  (intArray.seg ones (0 : Int) oc sorted)
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n) &&
(naive_C_Rules.func_ptr_spec ( &( "cmpi" ) ) (fun F =>
ALL x : Int,
ALL y : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((A, B) : Int × Int) =>
  (“ ((0 : Int) <= x) ” &&
  “ (x <= 100000) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= 100000) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y))))
(fun ((A, B) : Int × Int) (retval : Int) =>
  (“ (retval = (x - y)) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y)))) F)))
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values ((sad - (2 * two)) + (2 * two)) two blocks_2) ” &&
  “ (OptimizationSafetyBounds ((sad - (2 * two)) + (2 * two)) two blocks_2) ” &&
  “ (MinValue k two two) ” &&
  “ ((k - two) = (k - two)) ” &&
  “ ((sad - (2 * two)) = (((sad - (2 * two)) + (2 * two)) - (2 * two))) ” &&
  “ ((0 : Int) <= two) ” &&
  “ (two <= k) ” &&
  “ ((0 : Int) <= (k - two)) ” &&
  “ ((k - two) <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted_2)
  ** (intArray.undef_seg ones oc n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation blocks sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = oc)) (PreH4 : (k >= two)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH19 : (JointPairBlockPrefix values n sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH22 : (ExamOptimizationSummary values sad two blocks)) (PreH23 : (OptimizationSafetyBounds sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmpi" ) ) (fun F =>
ALL x : Int,
ALL y : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((A, B) : Int × Int) =>
  (“ ((0 : Int) <= x) ” &&
  “ (x <= 100000) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= 100000) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y))))
(fun ((A, B) : Int × Int) (retval : Int) =>
  (“ (retval = (x - y)) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y)))) F)))
|--
  “ (MinValue k two two) ” &&
  “ (OptimizationSafetyBounds ((sad - (2 * two)) + (2 * two)) two sorted) ” &&
  “ (ExamOptimizationSummary values ((sad - (2 * two)) + (2 * two)) two sorted) ” &&
  “ (Permutation sorted sorted) ”
  &&  emp
)

noncomputable def solver_entail_wit_16_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation blocks sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = oc)) (PreH4 : (k >= two)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH19 : (JointPairBlockPrefix values n sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH22 : (ExamOptimizationSummary values sad two blocks)) (PreH23 : (OptimizationSafetyBounds sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (MinValue k two two)

noncomputable def solver_entail_wit_16_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation blocks sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = oc)) (PreH4 : (k >= two)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH19 : (JointPairBlockPrefix values n sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH22 : (ExamOptimizationSummary values sad two blocks)) (PreH23 : (OptimizationSafetyBounds sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (OptimizationSafetyBounds ((sad - (2 * two)) + (2 * two)) two sorted)

noncomputable def solver_entail_wit_16_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation blocks sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = oc)) (PreH4 : (k >= two)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH19 : (JointPairBlockPrefix values n sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH22 : (ExamOptimizationSummary values sad two blocks)) (PreH23 : (OptimizationSafetyBounds sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (ExamOptimizationSummary values ((sad - (2 * two)) + (2 * two)) two sorted)

noncomputable def solver_entail_wit_16_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation blocks sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = oc)) (PreH4 : (k >= two)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH19 : (JointPairBlockPrefix values n sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH22 : (ExamOptimizationSummary values sad two blocks)) (PreH23 : (OptimizationSafetyBounds sad two blocks)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad < n)) (PreH26 : ((0 : Int) <= two)) (PreH27 : ((2 * two) <= n)) ,
  (Permutation sorted sorted)

noncomputable def solver_entail_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (allone : Int) (ones : Int) (oc : Int) (two : Int) (sad : Int) (use : Int) (k_2 : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (allone = (0 : Int))) (PreH6 : (ones ≠ (0 : Int))) (PreH7 : ((0 : Int) <= oc)) (PreH8 : (oc <= n)) (PreH9 : (((@Zlength Int) (blocks)) = oc)) (PreH10 : (((@Zlength Int) (sorted)) = oc)) (PreH11 : (Permutation blocks sorted)) (PreH12 : (increasing sorted)) (PreH13 : (ExamOptimizationSummary values (sad + (2 * use)) two blocks)) (PreH14 : (OptimizationSafetyBounds (sad + (2 * use)) two blocks)) (PreH15 : (MinValue k two use)) (PreH16 : (k_2 = (k - use))) (PreH17 : (sad = ((sad + (2 * use)) - (2 * use)))) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= k_2)) (PreH21 : (k_2 <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted)
  ** (intArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int), EX base_sad : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values base_sad two blocks_2) ” &&
  “ (OptimizationSafetyBounds base_sad two blocks_2) ” &&
  “ (MinValue k two use) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= k) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad <= n) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= n) ” &&
  “ (GreedyBlockState sorted_2 (0 : Int) (k - use) (base_sad - (2 * use)) k_2 sad) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted_2)
  ** (intArray.undef_seg ones oc n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (sorted : (List Int)) (allone : Int) (ones : Int) (oc : Int) (two : Int) (sad : Int) (use : Int) (k_2 : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (allone = (0 : Int))) (PreH6 : (ones ≠ (0 : Int))) (PreH7 : ((0 : Int) <= oc)) (PreH8 : (oc <= n)) (PreH9 : (((@Zlength Int) (blocks)) = oc)) (PreH10 : (((@Zlength Int) (sorted)) = oc)) (PreH11 : (Permutation blocks sorted)) (PreH12 : (increasing sorted)) (PreH13 : (ExamOptimizationSummary values (sad + (2 * use)) two blocks)) (PreH14 : (OptimizationSafetyBounds (sad + (2 * use)) two blocks)) (PreH15 : (MinValue k two use)) (PreH16 : (k_2 = (k - use))) (PreH17 : (sad = ((sad + (2 * use)) - (2 * use)))) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= k_2)) (PreH21 : (k_2 <= n)) ,
  TT && emp 
|--
  EX base_sad : Int,
  “ (ExamOptimizationSummary values base_sad two blocks) ” &&
  “ (OptimizationSafetyBounds base_sad two blocks) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((sad + (2 * use)) - (2 * use))) ” &&
  “ (((sad + (2 * use)) - (2 * use)) <= ((@Zlength Int) (values))) ” &&
  “ (GreedyBlockState sorted (0 : Int) (k - use) (base_sad - (2 * use)) (k - use) ((sad + (2 * use)) - (2 * use))) ”
  &&  emp
)

noncomputable def solver_entail_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int), EX base_sad_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values base_sad_2 two blocks_2) ” &&
  “ (OptimizationSafetyBounds base_sad_2 two blocks_2) ” &&
  “ (MinValue k two use) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= k) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= oc) ” &&
  “ ((0 : Int) <= (sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1))) ” &&
  “ ((sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1)) <= n) ” &&
  “ ((0 : Int) <= (k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))) ” &&
  “ ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int))) <= n) ” &&
  “ (GreedyBlockState sorted_2 (i + 1) (k - use) (base_sad_2 - (2 * use)) (k_2 - (Znth (i - (0 : Int)) sorted (0 : Int))) (sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1))) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted_2)
  ** (intArray.undef_seg ones oc n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  TT && emp 
|--
  EX base_sad_2 : Int,
  “ (ExamOptimizationSummary values base_sad_2 two blocks) ” &&
  “ (OptimizationSafetyBounds base_sad_2 two blocks) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (blocks))) ” &&
  “ ((0 : Int) <= (sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1))) ” &&
  “ ((sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1)) <= ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= (k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))) ” &&
  “ ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int))) <= ((@Zlength Int) (values))) ” &&
  “ (GreedyBlockState sorted (i + 1) (k - use) (base_sad_2 - (2 * use)) (k_2 - (Znth (i - (0 : Int)) sorted (0 : Int))) (sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_19_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - sad) >= (0 : Int))) (PreH2 : (k_2 > sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = (0 : Int))) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (((@Zlength Int) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted)) (PreH15 : (increasing sorted)) (PreH16 : (ExamOptimizationSummary values base_sad two blocks)) (PreH17 : (OptimizationSafetyBounds base_sad two blocks)) (PreH18 : (MinValue k two use)) (PreH19 : ((0 : Int) <= use)) (PreH20 : (use <= k)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= oc)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad <= n)) (PreH25 : ((0 : Int) <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted)
  ** (intArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int), EX base_sad_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values base_sad_2 two blocks_2) ” &&
  “ (Spec k values (sad - sad)) ” &&
  “ ((0 : Int) <= (sad - sad)) ” &&
  “ ((sad - sad) < n) ” &&
  “ ((0 : Int) <= allone) ” &&
  “ (allone <= 1) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= n) ” &&
  “ ((-n) <= sad) ” &&
  “ (sad <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted_2)
  ** (intArray.undef_seg ones oc n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - sad) >= (0 : Int))) (PreH2 : (k_2 > sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = (0 : Int))) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (((@Zlength Int) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted)) (PreH15 : (increasing sorted)) (PreH16 : (ExamOptimizationSummary values base_sad two blocks)) (PreH17 : (OptimizationSafetyBounds base_sad two blocks)) (PreH18 : (MinValue k two use)) (PreH19 : ((0 : Int) <= use)) (PreH20 : (use <= k)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= oc)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad <= n)) (PreH25 : ((0 : Int) <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  TT && emp 
|--
  “ (Spec k values (sad - sad)) ”
  &&  emp
)

noncomputable def solver_entail_wit_19_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - sad) >= (0 : Int))) (PreH2 : (k_2 > sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = (0 : Int))) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (((@Zlength Int) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted)) (PreH15 : (increasing sorted)) (PreH16 : (ExamOptimizationSummary values base_sad two blocks)) (PreH17 : (OptimizationSafetyBounds base_sad two blocks)) (PreH18 : (MinValue k two use)) (PreH19 : ((0 : Int) <= use)) (PreH20 : (use <= k)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= oc)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad <= n)) (PreH25 : ((0 : Int) <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (Spec k values (sad - sad))

noncomputable def solver_entail_wit_19_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - sad) >= (0 : Int))) (PreH2 : (k_2 > sad)) (PreH3 : ((Znth (i - (0 : Int)) sorted (0 : Int)) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = (0 : Int))) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Int) (blocks)) = oc)) (PreH14 : (((@Zlength Int) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted)) (PreH16 : (increasing sorted)) (PreH17 : (ExamOptimizationSummary values base_sad two blocks)) (PreH18 : (OptimizationSafetyBounds base_sad two blocks)) (PreH19 : (MinValue k two use)) (PreH20 : ((0 : Int) <= use)) (PreH21 : (use <= k)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= oc)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad <= n)) (PreH26 : ((0 : Int) <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int), EX base_sad_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values base_sad_2 two blocks_2) ” &&
  “ (Spec k values (sad - sad)) ” &&
  “ ((0 : Int) <= (sad - sad)) ” &&
  “ ((sad - sad) < n) ” &&
  “ ((0 : Int) <= allone) ” &&
  “ (allone <= 1) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= n) ” &&
  “ ((-n) <= sad) ” &&
  “ (sad <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted_2)
  ** (intArray.undef_seg ones oc n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - sad) >= (0 : Int))) (PreH2 : (k_2 > sad)) (PreH3 : ((Znth (i - (0 : Int)) sorted (0 : Int)) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = (0 : Int))) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Int) (blocks)) = oc)) (PreH14 : (((@Zlength Int) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted)) (PreH16 : (increasing sorted)) (PreH17 : (ExamOptimizationSummary values base_sad two blocks)) (PreH18 : (OptimizationSafetyBounds base_sad two blocks)) (PreH19 : (MinValue k two use)) (PreH20 : ((0 : Int) <= use)) (PreH21 : (use <= k)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= oc)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad <= n)) (PreH26 : ((0 : Int) <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  TT && emp 
|--
  “ (Spec k values (sad - sad)) ”
  &&  emp
)

noncomputable def solver_entail_wit_19_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - sad) >= (0 : Int))) (PreH2 : (k_2 > sad)) (PreH3 : ((Znth (i - (0 : Int)) sorted (0 : Int)) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = (0 : Int))) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Int) (blocks)) = oc)) (PreH14 : (((@Zlength Int) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted)) (PreH16 : (increasing sorted)) (PreH17 : (ExamOptimizationSummary values base_sad two blocks)) (PreH18 : (OptimizationSafetyBounds base_sad two blocks)) (PreH19 : (MinValue k two use)) (PreH20 : ((0 : Int) <= use)) (PreH21 : (use <= k)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= oc)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad <= n)) (PreH26 : ((0 : Int) <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (Spec k values (sad - sad))

noncomputable def solver_entail_wit_19_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - k_2) >= (0 : Int))) (PreH2 : (k_2 <= sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = (0 : Int))) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (((@Zlength Int) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted)) (PreH15 : (increasing sorted)) (PreH16 : (ExamOptimizationSummary values base_sad two blocks)) (PreH17 : (OptimizationSafetyBounds base_sad two blocks)) (PreH18 : (MinValue k two use)) (PreH19 : ((0 : Int) <= use)) (PreH20 : (use <= k)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= oc)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad <= n)) (PreH25 : ((0 : Int) <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted)
  ** (intArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int), EX base_sad_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values base_sad_2 two blocks_2) ” &&
  “ (Spec k values (sad - k_2)) ” &&
  “ ((0 : Int) <= (sad - k_2)) ” &&
  “ ((sad - k_2) < n) ” &&
  “ ((0 : Int) <= allone) ” &&
  “ (allone <= 1) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= n) ” &&
  “ ((-n) <= k_2) ” &&
  “ (k_2 <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted_2)
  ** (intArray.undef_seg ones oc n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - k_2) >= (0 : Int))) (PreH2 : (k_2 <= sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = (0 : Int))) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (((@Zlength Int) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted)) (PreH15 : (increasing sorted)) (PreH16 : (ExamOptimizationSummary values base_sad two blocks)) (PreH17 : (OptimizationSafetyBounds base_sad two blocks)) (PreH18 : (MinValue k two use)) (PreH19 : ((0 : Int) <= use)) (PreH20 : (use <= k)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= oc)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad <= n)) (PreH25 : ((0 : Int) <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  TT && emp 
|--
  “ ((sad - k_2) < n) ” &&
  “ (Spec k values (sad - k_2)) ”
  &&  emp
)

noncomputable def solver_entail_wit_19_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - k_2) >= (0 : Int))) (PreH2 : (k_2 <= sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = (0 : Int))) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (((@Zlength Int) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted)) (PreH15 : (increasing sorted)) (PreH16 : (ExamOptimizationSummary values base_sad two blocks)) (PreH17 : (OptimizationSafetyBounds base_sad two blocks)) (PreH18 : (MinValue k two use)) (PreH19 : ((0 : Int) <= use)) (PreH20 : (use <= k)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= oc)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad <= n)) (PreH25 : ((0 : Int) <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  ((sad - k_2) < n)

noncomputable def solver_entail_wit_19_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - k_2) >= (0 : Int))) (PreH2 : (k_2 <= sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = (0 : Int))) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (((@Zlength Int) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted)) (PreH15 : (increasing sorted)) (PreH16 : (ExamOptimizationSummary values base_sad two blocks)) (PreH17 : (OptimizationSafetyBounds base_sad two blocks)) (PreH18 : (MinValue k two use)) (PreH19 : ((0 : Int) <= use)) (PreH20 : (use <= k)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= oc)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad <= n)) (PreH25 : ((0 : Int) <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (Spec k values (sad - k_2))

noncomputable def solver_entail_wit_19_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - k_2) >= (0 : Int))) (PreH2 : (k_2 <= sad)) (PreH3 : ((Znth (i - (0 : Int)) sorted (0 : Int)) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = (0 : Int))) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Int) (blocks)) = oc)) (PreH14 : (((@Zlength Int) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted)) (PreH16 : (increasing sorted)) (PreH17 : (ExamOptimizationSummary values base_sad two blocks)) (PreH18 : (OptimizationSafetyBounds base_sad two blocks)) (PreH19 : (MinValue k two use)) (PreH20 : ((0 : Int) <= use)) (PreH21 : (use <= k)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= oc)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad <= n)) (PreH26 : ((0 : Int) <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int), EX base_sad_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values base_sad_2 two blocks_2) ” &&
  “ (Spec k values (sad - k_2)) ” &&
  “ ((0 : Int) <= (sad - k_2)) ” &&
  “ ((sad - k_2) < n) ” &&
  “ ((0 : Int) <= allone) ” &&
  “ (allone <= 1) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= n) ” &&
  “ ((-n) <= k_2) ” &&
  “ (k_2 <= n) ”
  &&  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted_2)
  ** (intArray.undef_seg ones oc n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - k_2) >= (0 : Int))) (PreH2 : (k_2 <= sad)) (PreH3 : ((Znth (i - (0 : Int)) sorted (0 : Int)) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = (0 : Int))) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Int) (blocks)) = oc)) (PreH14 : (((@Zlength Int) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted)) (PreH16 : (increasing sorted)) (PreH17 : (ExamOptimizationSummary values base_sad two blocks)) (PreH18 : (OptimizationSafetyBounds base_sad two blocks)) (PreH19 : (MinValue k two use)) (PreH20 : ((0 : Int) <= use)) (PreH21 : (use <= k)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= oc)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad <= n)) (PreH26 : ((0 : Int) <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  TT && emp 
|--
  “ ((sad - k_2) < n) ” &&
  “ (Spec k values (sad - k_2)) ”
  &&  emp
)

noncomputable def solver_entail_wit_19_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - k_2) >= (0 : Int))) (PreH2 : (k_2 <= sad)) (PreH3 : ((Znth (i - (0 : Int)) sorted (0 : Int)) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = (0 : Int))) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Int) (blocks)) = oc)) (PreH14 : (((@Zlength Int) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted)) (PreH16 : (increasing sorted)) (PreH17 : (ExamOptimizationSummary values base_sad two blocks)) (PreH18 : (OptimizationSafetyBounds base_sad two blocks)) (PreH19 : (MinValue k two use)) (PreH20 : ((0 : Int) <= use)) (PreH21 : (use <= k)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= oc)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad <= n)) (PreH26 : ((0 : Int) <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  ((sad - k_2) < n)

noncomputable def solver_entail_wit_19_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((sad - k_2) >= (0 : Int))) (PreH2 : (k_2 <= sad)) (PreH3 : ((Znth (i - (0 : Int)) sorted (0 : Int)) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = (0 : Int))) (PreH10 : (ones ≠ (0 : Int))) (PreH11 : ((0 : Int) <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Int) (blocks)) = oc)) (PreH14 : (((@Zlength Int) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted)) (PreH16 : (increasing sorted)) (PreH17 : (ExamOptimizationSummary values base_sad two blocks)) (PreH18 : (OptimizationSafetyBounds base_sad two blocks)) (PreH19 : (MinValue k two use)) (PreH20 : ((0 : Int) <= use)) (PreH21 : (use <= k)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= oc)) (PreH24 : ((0 : Int) <= sad)) (PreH25 : (sad <= n)) (PreH26 : ((0 : Int) <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (Spec k values (sad - k_2))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (ones : Int) (oc : Int) (two : Int) (sad : Int) (allone : Int) (use : Int) (k_2 : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (ones ≠ (0 : Int))) (PreH6 : ((0 : Int) <= oc)) (PreH7 : (oc <= n)) (PreH8 : (((@Zlength Int) (blocks)) = oc)) (PreH9 : (((@Zlength Int) (sorted)) = oc)) (PreH10 : (Permutation blocks sorted)) (PreH11 : (increasing sorted)) (PreH12 : (ExamOptimizationSummary values base_sad two blocks)) (PreH13 : (Spec k values sad)) (PreH14 : ((0 : Int) <= sad)) (PreH15 : (sad < n)) (PreH16 : ((0 : Int) <= allone)) (PreH17 : (allone <= 1)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= n)) (PreH20 : ((-n) <= k_2)) (PreH21 : (k_2 <= n)) ,
  (int64Array.full a n values)
|--
  “ (Spec k values sad) ”
  &&  (int64Array.full a n values)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (k = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) (PreH13 : (allone ≠ (0 : Int))) ,
  (int64Array.full a n values)
|--
  “ (Spec k values (0 : Int)) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (k = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) (PreH13 : (allone ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (Spec n values (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (k = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) (PreH13 : (allone ≠ (0 : Int))) ,
  (Spec n values (0 : Int))

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (k ≠ n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) (PreH13 : (allone ≠ (0 : Int))) ,
  (int64Array.full a n values)
|--
  “ (Spec k values (n - k)) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (k ≠ n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) (PreH13 : (allone ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (Spec k values (n - k)) ”
  &&  emp
)

noncomputable def solver_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (k ≠ n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone)) (PreH13 : (allone ≠ (0 : Int))) ,
  (Spec k values (n - k))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (i : Int) (allone : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone)) ,
  (int64Array.full a n values)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= allone) ” &&
  “ (allone <= 1) ” &&
  “ (AllOnePrefix values i allone) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (two = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : ((0 : Int) <= sad)) (PreH13 : (sad <= i)) (PreH14 : (CoprimeEdgePrefixCount values i sad)) ,
  (int64Array.full a n values)
|--
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (two = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad <= i) ” &&
  “ (CoprimeEdgePrefixCount values i sad) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (two = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : ((0 : Int) <= sad)) (PreH13 : (sad <= i)) (PreH14 : (CoprimeEdgePrefixCount values i sad)) ,
  (int64Array.full a n values)
|--
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (two = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad <= i) ” &&
  “ (CoprimeEdgePrefixCount values i sad) ”
  &&  (((a + ((i + 1) * sizeof(INT64)))) # Int64 |-> ((Znth (i + 1) values (0 : Int))))
  ** (int64Array.missing_i a (i + 1) (0 : Int) n values)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (two : Int) (i : Int) (sad : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (two = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : ((0 : Int) <= sad)) (PreH13 : (sad <= i)) (PreH14 : (CoprimeEdgePrefixCount values i sad)) ,
  (int64Array.full a n values)
|--
  “ ((0 : Int) <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 1000000000) ” &&
  “ ((0 : Int) <= (Znth (i + 1) values (0 : Int))) ” &&
  “ ((Znth (i + 1) values (0 : Int)) <= 1000000000) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (two = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad <= i) ” &&
  “ (CoprimeEdgePrefixCount values i sad) ”
  &&  (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : ((Znth (i - 1) values (0 : Int)) = 1)) (PreH17 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i) ” &&
  “ ((Znth (i - 1) values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i two) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : ((Znth i values (0 : Int)) = 1)) (PreH17 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i) ” &&
  “ ((Znth i values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i two) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((2 * two) <= i)) (PreH16 : (i = (0 : Int))) (PreH17 : (PairSavingsPrefix values i two)) ,
  (int64Array.full a n values)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i) ” &&
  “ (i = (0 : Int)) ” &&
  “ (PairSavingsPrefix values i two) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH10 : ((0 : Int) <= sad)) (PreH11 : (sad < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= two)) (PreH15 : ((0 : Int) <= run)) (PreH16 : (run <= (i + 1))) (PreH17 : (PairRunSuffix values (i + 1) run)) (PreH18 : (scan_savings = (two + (Z.quot run 2)))) (PreH19 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
|--
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run <= (i + 1)) ” &&
  “ (PairRunSuffix values (i + 1) run) ” &&
  “ (scan_savings = (two + (Z.quot run 2))) ” &&
  “ (PairSavingsScan values (i + 1) two run scan_savings) ”
  &&  (((a + ((i + 1) * sizeof(INT64)))) # Int64 |-> ((Znth (i + 1) values (0 : Int))))
  ** (int64Array.missing_i a (i + 1) (0 : Int) n values)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((0 : Int) <= run)) (PreH17 : (run <= (i + 1))) (PreH18 : (PairRunSuffix values (i + 1) run)) (PreH19 : (scan_savings = (two + (Z.quot run 2)))) (PreH20 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
|--
  “ ((Znth (i + 1) values (0 : Int)) ≠ 1) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run <= (i + 1)) ” &&
  “ (PairRunSuffix values (i + 1) run) ” &&
  “ (scan_savings = (two + (Z.quot run 2))) ” &&
  “ (PairSavingsScan values (i + 1) two run scan_savings) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((0 : Int) <= run)) (PreH17 : (run <= (i + 1))) (PreH18 : (PairRunSuffix values (i + 1) run)) (PreH19 : (scan_savings = (two + (Z.quot run 2)))) (PreH20 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
|--
  “ ((Znth (i + 1) values (0 : Int)) ≠ 1) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run <= (i + 1)) ” &&
  “ (PairRunSuffix values (i + 1) run) ” &&
  “ (scan_savings = (two + (Z.quot run 2))) ” &&
  “ (PairSavingsScan values (i + 1) two run scan_savings) ”
  &&  (((a + ((i + 1) * sizeof(INT64)))) # Int64 |-> ((Znth (i + 1) values (0 : Int))))
  ** (int64Array.missing_i a (i + 1) (0 : Int) n values)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (i : Int) (two : Int) (run : Int) (scan_savings : Int) ,
forall (PreH1 : ((Znth (i + 1) values (0 : Int)) ≠ 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH8 : (allone = (0 : Int))) (PreH9 : (AllOnePrefix values n allone)) (PreH10 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= two)) (PreH16 : ((0 : Int) <= run)) (PreH17 : (run <= (i + 1))) (PreH18 : (PairRunSuffix values (i + 1) run)) (PreH19 : (scan_savings = (two + (Z.quot run 2)))) (PreH20 : (PairSavingsScan values (i + 1) two run scan_savings)) ,
  (int64Array.full a n values)
|--
  “ ((0 : Int) <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 1000000000) ” &&
  “ ((0 : Int) <= (Znth (i + 1) values (0 : Int))) ” &&
  “ ((Znth (i + 1) values (0 : Int)) <= 1000000000) ” &&
  “ ((Znth (i + 1) values (0 : Int)) ≠ 1) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run <= (i + 1)) ” &&
  “ (PairRunSuffix values (i + 1) run) ” &&
  “ (scan_savings = (two + (Z.quot run 2))) ” &&
  “ (PairSavingsScan values (i + 1) two run scan_savings) ”
  &&  (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (allone : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH6 : (allone = (0 : Int))) (PreH7 : (AllOnePrefix values n allone)) (PreH8 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH9 : (PairSavingsPrefix values n two)) (PreH10 : (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int))) (PreH11 : ((0 : Int) <= sad)) (PreH12 : (sad < n)) (PreH13 : ((0 : Int) <= two)) (PreH14 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
|--
  “ ((0 : Int) <= n) ” &&
  “ ((n * sizeof(INT)) = (n * sizeof(INT))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int)) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth (i - 1) values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i) ” &&
  “ (((@Zlength Int) (blocks)) = oc) ” &&
  “ ((Znth (i - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i blocks) ” &&
  “ (JointPairBlockPrefix values i sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : ((Znth i values (0 : Int)) ≠ 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i) ” &&
  “ (((@Zlength Int) (blocks)) = oc) ” &&
  “ ((Znth i values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i blocks) ” &&
  “ (JointPairBlockPrefix values i sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Int) (blocks)) = oc)) (PreH15 : (i = (0 : Int))) (PreH16 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH17 : (PairSavingsPrefix values n two)) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks)) (PreH19 : (JointPairBlockPrefix values i sad two blocks)) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i) ” &&
  “ (((@Zlength Int) (blocks)) = oc) ” &&
  “ (i = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i blocks) ” &&
  “ (JointPairBlockPrefix values i sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= l)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH17 : ((Znth l values (0 : Int)) = 1)) (PreH18 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH19 : (PairSavingsPrefix values n two)) (PreH20 : (CanonicalOneRunScanState values l i blocks)) (PreH21 : (JointPairBlockPrefix values l sad two blocks)) (PreH22 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad < n)) (PreH25 : ((0 : Int) <= two)) (PreH26 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= l) ” &&
  “ (((@Zlength Int) (blocks)) = oc) ” &&
  “ ((Znth (l - 1) values (0 : Int)) ≠ 1) ” &&
  “ ((Znth l values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values l i blocks) ” &&
  “ (JointPairBlockPrefix values l sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= oc)) (PreH14 : (oc <= l)) (PreH15 : (((@Zlength Int) (blocks)) = oc)) (PreH16 : (l = (0 : Int))) (PreH17 : ((Znth l values (0 : Int)) = 1)) (PreH18 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH19 : (PairSavingsPrefix values n two)) (PreH20 : (CanonicalOneRunScanState values l i blocks)) (PreH21 : (JointPairBlockPrefix values l sad two blocks)) (PreH22 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH23 : ((0 : Int) <= sad)) (PreH24 : (sad < n)) (PreH25 : ((0 : Int) <= two)) (PreH26 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= l) ” &&
  “ (((@Zlength Int) (blocks)) = oc) ” &&
  “ (l = (0 : Int)) ” &&
  “ ((Znth l values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values l i blocks) ” &&
  “ (JointPairBlockPrefix values l sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (l : Int) (i : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (l > (0 : Int))) (PreH3 : ((Znth i values (0 : Int)) ≠ 1)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (allone = (0 : Int))) (PreH11 : (AllOnePrefix values n allone)) (PreH12 : (ones ≠ (0 : Int))) (PreH13 : ((0 : Int) <= l)) (PreH14 : (l <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= oc)) (PreH17 : (oc <= l)) (PreH18 : (((@Zlength Int) (blocks)) = oc)) (PreH19 : ((Znth (l - 1) values (0 : Int)) ≠ 1)) (PreH20 : ((Znth l values (0 : Int)) = 1)) (PreH21 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH22 : (PairSavingsPrefix values n two)) (PreH23 : (CanonicalOneRunScanState values l i blocks)) (PreH24 : (JointPairBlockPrefix values l sad two blocks)) (PreH25 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH26 : ((0 : Int) <= sad)) (PreH27 : (sad < n)) (PreH28 : ((0 : Int) <= two)) (PreH29 : ((2 * two) <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n)
|--
  “ (i < n) ” &&
  “ (l > (0 : Int)) ” &&
  “ ((Znth i values (0 : Int)) ≠ 1) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= l) ” &&
  “ (((@Zlength Int) (blocks)) = oc) ” &&
  “ ((Znth (l - 1) values (0 : Int)) ≠ 1) ” &&
  “ ((Znth l values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values l i blocks) ” &&
  “ (JointPairBlockPrefix values l sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (((ones + (oc * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ones (oc + 1) n)
  ** (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (k < two)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH14 : (PairSavingsPrefix values n two)) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH16 : (JointPairBlockPrefix values n sad two blocks)) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH19 : (ExamOptimizationSummary values sad two blocks)) (PreH20 : (OptimizationSafetyBounds sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
(  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n) &&
(naive_C_Rules.func_ptr_spec ( &( "cmpi" ) ) (fun F =>
ALL x : Int,
ALL y : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((A, B) : Int × Int) =>
  (“ ((0 : Int) <= x) ” &&
  “ (x <= 100000) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= 100000) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y))))
(fun ((A, B) : Int × Int) (retval : Int) =>
  (“ (retval = (x - y)) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y)))) F)))
|--
(  “ (oc = ((@Zlength Int) (blocks))) ” &&
  “ (sizeof(INT) = sizeof(INT)) ” &&
  “ (k < two) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks) ” &&
  “ (JointPairBlockPrefix values n sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ (ExamJointOptimizationCertificate values sad two blocks) ” &&
  “ (ExamOptimizationSummary values sad two blocks) ” &&
  “ (OptimizationSafetyBounds sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (intArray.seg ones (0 : Int) oc blocks)
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n) &&
(naive_C_Rules.func_ptr_spec ( &( "cmpi" ) ) (fun F =>
ALL x : Int,
ALL y : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((A, B) : Int × Int) =>
  (“ ((0 : Int) <= x) ” &&
  “ (x <= 100000) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= 100000) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y))))
(fun ((A, B) : Int × Int) (retval : Int) =>
  (“ (retval = (x - y)) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y)))) F)))

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (allone : Int) (ones : Int) (oc : Int) (sad : Int) (two : Int) ,
forall (PreH1 : (k >= two)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH7 : (allone = (0 : Int))) (PreH8 : (AllOnePrefix values n allone)) (PreH9 : (ones ≠ (0 : Int))) (PreH10 : ((0 : Int) <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Int) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1) sad)) (PreH14 : (PairSavingsPrefix values n two)) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks)) (PreH16 : (JointPairBlockPrefix values n sad two blocks)) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks)) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks)) (PreH19 : (ExamOptimizationSummary values sad two blocks)) (PreH20 : (OptimizationSafetyBounds sad two blocks)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad < n)) (PreH23 : ((0 : Int) <= two)) (PreH24 : ((2 * two) <= n)) ,
(  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc blocks)
  ** (intArray.undef_seg ones oc n) &&
(naive_C_Rules.func_ptr_spec ( &( "cmpi" ) ) (fun F =>
ALL x : Int,
ALL y : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((A, B) : Int × Int) =>
  (“ ((0 : Int) <= x) ” &&
  “ (x <= 100000) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= 100000) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y))))
(fun ((A, B) : Int × Int) (retval : Int) =>
  (“ (retval = (x - y)) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y)))) F)))
|--
(  “ (oc = ((@Zlength Int) (blocks))) ” &&
  “ (sizeof(INT) = sizeof(INT)) ” &&
  “ (k >= two) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks) ” &&
  “ (JointPairBlockPrefix values n sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ (ExamJointOptimizationCertificate values sad two blocks) ” &&
  “ (ExamOptimizationSummary values sad two blocks) ” &&
  “ (OptimizationSafetyBounds sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (intArray.seg ones (0 : Int) oc blocks)
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n) &&
(naive_C_Rules.func_ptr_spec ( &( "cmpi" ) ) (fun F =>
ALL x : Int,
ALL y : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((A, B) : Int × Int) =>
  (“ ((0 : Int) <= x) ” &&
  “ (x <= 100000) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= 100000) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y))))
(fun ((A, B) : Int × Int) (retval : Int) =>
  (“ (retval = (x - y)) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y)))) F)))

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : (i < oc)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (allone = (0 : Int))) (PreH7 : (ones ≠ (0 : Int))) (PreH8 : ((0 : Int) <= oc)) (PreH9 : (oc <= n)) (PreH10 : (((@Zlength Int) (blocks)) = oc)) (PreH11 : (((@Zlength Int) (sorted)) = oc)) (PreH12 : (Permutation blocks sorted)) (PreH13 : (increasing sorted)) (PreH14 : (ExamOptimizationSummary values base_sad two blocks)) (PreH15 : (OptimizationSafetyBounds base_sad two blocks)) (PreH16 : (MinValue k two use)) (PreH17 : ((0 : Int) <= use)) (PreH18 : (use <= k)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= oc)) (PreH21 : ((0 : Int) <= sad)) (PreH22 : (sad <= n)) (PreH23 : ((0 : Int) <= k_2)) (PreH24 : (k_2 <= n)) (PreH25 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted)
  ** (intArray.undef_seg ones oc n)
|--
  “ (i < oc) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks)) = oc) ” &&
  “ (((@Zlength Int) (sorted)) = oc) ” &&
  “ (Permutation blocks sorted) ” &&
  “ (increasing sorted) ” &&
  “ (ExamOptimizationSummary values base_sad two blocks) ” &&
  “ (OptimizationSafetyBounds base_sad two blocks) ” &&
  “ (MinValue k two use) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= oc) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad <= n) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= n) ” &&
  “ (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad) ”
  &&  (((ones + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) sorted (0 : Int))))
  ** (intArray.missing_i ones i (0 : Int) oc sorted)
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2) ” &&
  “ (i < oc) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks)) = oc) ” &&
  “ (((@Zlength Int) (sorted)) = oc) ” &&
  “ (Permutation blocks sorted) ” &&
  “ (increasing sorted) ” &&
  “ (ExamOptimizationSummary values base_sad two blocks) ” &&
  “ (OptimizationSafetyBounds base_sad two blocks) ” &&
  “ (MinValue k two use) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= oc) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad <= n) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= n) ” &&
  “ (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad) ”
  &&  (((ones + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) sorted (0 : Int))))
  ** (intArray.missing_i ones i (0 : Int) oc sorted)
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (allone : Int) (ones : Int) (oc : Int) (two : Int) (use : Int) (i : Int) (sad : Int) (k_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = (0 : Int))) (PreH8 : (ones ≠ (0 : Int))) (PreH9 : ((0 : Int) <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Int) (blocks)) = oc)) (PreH12 : (((@Zlength Int) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted)) (PreH14 : (increasing sorted)) (PreH15 : (ExamOptimizationSummary values base_sad two blocks)) (PreH16 : (OptimizationSafetyBounds base_sad two blocks)) (PreH17 : (MinValue k two use)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= k)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= oc)) (PreH22 : ((0 : Int) <= sad)) (PreH23 : (sad <= n)) (PreH24 : ((0 : Int) <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad)) ,
  (intArray.seg ones (0 : Int) oc sorted)
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((Znth (i - (0 : Int)) sorted (0 : Int)) <= k_2) ” &&
  “ (i < oc) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks)) = oc) ” &&
  “ (((@Zlength Int) (sorted)) = oc) ” &&
  “ (Permutation blocks sorted) ” &&
  “ (increasing sorted) ” &&
  “ (ExamOptimizationSummary values base_sad two blocks) ” &&
  “ (OptimizationSafetyBounds base_sad two blocks) ” &&
  “ (MinValue k two use) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= oc) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad <= n) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= n) ” &&
  “ (GreedyBlockState sorted i (k - use) (base_sad - (2 * use)) k_2 sad) ”
  &&  (((ones + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) sorted (0 : Int))))
  ** (intArray.missing_i ones i (0 : Int) oc sorted)
  ** (int64Array.full a n values)
  ** (intArray.undef_seg ones oc n)

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (blocks : (List Int)) (sorted : (List Int)) (base_sad : Int) (ones : Int) (oc : Int) (two : Int) (sad : Int) (allone : Int) (use : Int) (k_2 : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (ones ≠ (0 : Int))) (PreH6 : ((0 : Int) <= oc)) (PreH7 : (oc <= n)) (PreH8 : (((@Zlength Int) (blocks)) = oc)) (PreH9 : (((@Zlength Int) (sorted)) = oc)) (PreH10 : (Permutation blocks sorted)) (PreH11 : (increasing sorted)) (PreH12 : (ExamOptimizationSummary values base_sad two blocks)) (PreH13 : (Spec k values sad)) (PreH14 : ((0 : Int) <= sad)) (PreH15 : (sad < n)) (PreH16 : ((0 : Int) <= allone)) (PreH17 : (allone <= 1)) (PreH18 : ((0 : Int) <= use)) (PreH19 : (use <= n)) (PreH20 : ((-n) <= k_2)) (PreH21 : (k_2 <= n)) ,
  (int64Array.full a n values)
  ** (intArray.seg ones (0 : Int) oc sorted)
  ** (intArray.undef_seg ones oc n)
|--
  “ ((0 : Int) <= ((@Zlength Int) (blocks))) ” &&
  “ (((@Zlength Int) (blocks)) <= ((@Zlength Int) (values))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks)) = oc) ” &&
  “ (((@Zlength Int) (sorted)) = oc) ” &&
  “ (Permutation blocks sorted) ” &&
  “ (increasing sorted) ” &&
  “ (ExamOptimizationSummary values base_sad two blocks) ” &&
  “ (Spec k values sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= allone) ” &&
  “ (allone <= 1) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= n) ” &&
  “ ((-n) <= k_2) ” &&
  “ (k_2 <= n) ”
  &&  (intArray.seg ones (0 : Int) ((@Zlength Int) (blocks)) sorted)
  ** (intArray.undef_seg ones ((@Zlength Int) (blocks)) ((@Zlength Int) (values)))
  ** (int64Array.full a n values)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_gcdll_safety_wit_1 : gcdll_safety_wit_1 (programVariables := programVariables)
  proof_of_cmpi_safety_wit_1 : cmpi_safety_wit_1 (programVariables := programVariables)
  proof_of_cmpi_return_wit_1 : cmpi_return_wit_1 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_51 : solver_safety_wit_51 (programVariables := programVariables)
  proof_of_solver_safety_wit_52 : solver_safety_wit_52 (programVariables := programVariables)
  proof_of_solver_safety_wit_53 : solver_safety_wit_53 (programVariables := programVariables)
  proof_of_solver_safety_wit_54 : solver_safety_wit_54 (programVariables := programVariables)
  proof_of_solver_safety_wit_55 : solver_safety_wit_55 (programVariables := programVariables)
  proof_of_solver_safety_wit_56 : solver_safety_wit_56 (programVariables := programVariables)
  proof_of_solver_safety_wit_57 : solver_safety_wit_57 (programVariables := programVariables)
  proof_of_solver_safety_wit_59 : solver_safety_wit_59 (programVariables := programVariables)
  proof_of_solver_safety_wit_60 : solver_safety_wit_60 (programVariables := programVariables)
  proof_of_solver_safety_wit_62 : solver_safety_wit_62 (programVariables := programVariables)
  proof_of_solver_safety_wit_63 : solver_safety_wit_63 (programVariables := programVariables)
  proof_of_solver_safety_wit_64 : solver_safety_wit_64 (programVariables := programVariables)
  proof_of_solver_safety_wit_65 : solver_safety_wit_65 (programVariables := programVariables)
  proof_of_solver_safety_wit_66 : solver_safety_wit_66 (programVariables := programVariables)
  proof_of_solver_safety_wit_67 : solver_safety_wit_67 (programVariables := programVariables)
  proof_of_solver_safety_wit_68 : solver_safety_wit_68 (programVariables := programVariables)
  proof_of_solver_safety_wit_69 : solver_safety_wit_69 (programVariables := programVariables)
  proof_of_solver_safety_wit_70 : solver_safety_wit_70 (programVariables := programVariables)
  proof_of_solver_safety_wit_71 : solver_safety_wit_71 (programVariables := programVariables)
  proof_of_solver_safety_wit_72 : solver_safety_wit_72 (programVariables := programVariables)
  proof_of_solver_safety_wit_73 : solver_safety_wit_73 (programVariables := programVariables)
  proof_of_solver_safety_wit_74 : solver_safety_wit_74 (programVariables := programVariables)
  proof_of_solver_safety_wit_75 : solver_safety_wit_75 (programVariables := programVariables)
  proof_of_solver_safety_wit_76 : solver_safety_wit_76 (programVariables := programVariables)
  proof_of_solver_safety_wit_77 : solver_safety_wit_77 (programVariables := programVariables)
  proof_of_solver_safety_wit_78 : solver_safety_wit_78 (programVariables := programVariables)
  proof_of_solver_safety_wit_79 : solver_safety_wit_79 (programVariables := programVariables)
  proof_of_solver_safety_wit_80 : solver_safety_wit_80 (programVariables := programVariables)
  proof_of_solver_safety_wit_81 : solver_safety_wit_81 (programVariables := programVariables)
  proof_of_solver_safety_wit_82 : solver_safety_wit_82 (programVariables := programVariables)
  proof_of_solver_safety_wit_83 : solver_safety_wit_83 (programVariables := programVariables)
  proof_of_solver_safety_wit_84 : solver_safety_wit_84 (programVariables := programVariables)
  proof_of_solver_safety_wit_85 : solver_safety_wit_85 (programVariables := programVariables)
  proof_of_solver_safety_wit_86 : solver_safety_wit_86 (programVariables := programVariables)
  proof_of_solver_safety_wit_87 : solver_safety_wit_87 (programVariables := programVariables)
  proof_of_solver_safety_wit_88 : solver_safety_wit_88 (programVariables := programVariables)
  proof_of_solver_safety_wit_89 : solver_safety_wit_89 (programVariables := programVariables)
  proof_of_solver_safety_wit_90 : solver_safety_wit_90 (programVariables := programVariables)
  proof_of_solver_safety_wit_91 : solver_safety_wit_91 (programVariables := programVariables)
  proof_of_solver_safety_wit_92 : solver_safety_wit_92 (programVariables := programVariables)
  proof_of_solver_safety_wit_93 : solver_safety_wit_93 (programVariables := programVariables)
  proof_of_solver_safety_wit_94 : solver_safety_wit_94 (programVariables := programVariables)
  proof_of_solver_safety_wit_95 : solver_safety_wit_95 (programVariables := programVariables)
  proof_of_solver_safety_wit_96 : solver_safety_wit_96 (programVariables := programVariables)
  proof_of_solver_safety_wit_97 : solver_safety_wit_97 (programVariables := programVariables)
  proof_of_solver_safety_wit_98 : solver_safety_wit_98 (programVariables := programVariables)
  proof_of_solver_safety_wit_99 : solver_safety_wit_99 (programVariables := programVariables)
  proof_of_solver_safety_wit_100 : solver_safety_wit_100 (programVariables := programVariables)
  proof_of_solver_safety_wit_101 : solver_safety_wit_101 (programVariables := programVariables)
  proof_of_solver_safety_wit_102 : solver_safety_wit_102 (programVariables := programVariables)
  proof_of_solver_safety_wit_103 : solver_safety_wit_103 (programVariables := programVariables)
  proof_of_solver_safety_wit_104 : solver_safety_wit_104 (programVariables := programVariables)
  proof_of_solver_safety_wit_105 : solver_safety_wit_105 (programVariables := programVariables)
  proof_of_solver_safety_wit_106 : solver_safety_wit_106 (programVariables := programVariables)
  proof_of_solver_safety_wit_107 : solver_safety_wit_107 (programVariables := programVariables)
  proof_of_solver_safety_wit_110 : solver_safety_wit_110 (programVariables := programVariables)
  proof_of_solver_safety_wit_111 : solver_safety_wit_111 (programVariables := programVariables)
  proof_of_solver_safety_wit_112 : solver_safety_wit_112 (programVariables := programVariables)
  proof_of_solver_safety_wit_113 : solver_safety_wit_113 (programVariables := programVariables)
  proof_of_solver_safety_wit_114 : solver_safety_wit_114 (programVariables := programVariables)
  proof_of_solver_safety_wit_115 : solver_safety_wit_115 (programVariables := programVariables)
  proof_of_solver_safety_wit_116 : solver_safety_wit_116 (programVariables := programVariables)
  proof_of_solver_safety_wit_117 : solver_safety_wit_117 (programVariables := programVariables)
  proof_of_solver_safety_wit_118 : solver_safety_wit_118 (programVariables := programVariables)
  proof_of_solver_safety_wit_119 : solver_safety_wit_119 (programVariables := programVariables)
  proof_of_solver_safety_wit_120 : solver_safety_wit_120 (programVariables := programVariables)
  proof_of_solver_safety_wit_121 : solver_safety_wit_121 (programVariables := programVariables)
  proof_of_solver_safety_wit_122 : solver_safety_wit_122 (programVariables := programVariables)
  proof_of_solver_safety_wit_123 : solver_safety_wit_123 (programVariables := programVariables)
  proof_of_solver_safety_wit_124 : solver_safety_wit_124 (programVariables := programVariables)
  proof_of_solver_safety_wit_125 : solver_safety_wit_125 (programVariables := programVariables)
  proof_of_solver_entail_wit_15 : solver_entail_wit_15 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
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
  proof_of_gcdll_entail_wit_1 : gcdll_entail_wit_1 (programVariables := programVariables)
  proof_of_gcdll_entail_wit_2 : gcdll_entail_wit_2 (programVariables := programVariables)
  proof_of_gcdll_return_wit_1 : gcdll_return_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_50 : solver_safety_wit_50 (programVariables := programVariables)
  proof_of_solver_safety_wit_58 : solver_safety_wit_58 (programVariables := programVariables)
  proof_of_solver_safety_wit_61 : solver_safety_wit_61 (programVariables := programVariables)
  proof_of_solver_safety_wit_108 : solver_safety_wit_108 (programVariables := programVariables)
  proof_of_solver_safety_wit_109 : solver_safety_wit_109 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_3 : solver_entail_wit_8_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_4 : solver_entail_wit_8_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_5 : solver_entail_wit_8_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_3 : solver_entail_wit_9_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_3 : solver_entail_wit_13_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_4 : solver_entail_wit_13_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_5 : solver_entail_wit_13_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_6 : solver_entail_wit_13_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_7 : solver_entail_wit_13_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_8 : solver_entail_wit_13_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_9 : solver_entail_wit_13_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_16_1 : solver_entail_wit_16_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_16_2 : solver_entail_wit_16_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_17 : solver_entail_wit_17 (programVariables := programVariables)
  proof_of_solver_entail_wit_18 : solver_entail_wit_18 (programVariables := programVariables)
  proof_of_solver_entail_wit_19_1 : solver_entail_wit_19_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_19_2 : solver_entail_wit_19_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_19_3 : solver_entail_wit_19_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_19_4 : solver_entail_wit_19_4 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal
