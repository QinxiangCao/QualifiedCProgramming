import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P021_2030C_a_true_battle_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (n - 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (n - 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH5 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH6 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoAdjacentOnesBefore values i)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH5 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH6 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoAdjacentOnesBefore values i)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH6 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH7 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH7 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH8 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH7 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH8 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH7 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH8 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth (i + 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH8 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH9 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH6 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH7 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (NoAdjacentOnesBefore values i)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH7 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH8 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH7 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH8 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth (i + 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH8 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH9 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth (i + 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH8 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH9 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (n - 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49))) ” &&
  “ ((Znth (0 : Int) values (0 : Int)) ≠ 49) ” &&
  “ ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ (NoAdjacentOnesBefore values (0 : Int)) ”
  &&  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (values : (List Int)) (n : Int) ,
forall (PreH1 : ((Znth (n - 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  TT && emp 
|--
  “ (NoAdjacentOnesBefore values (0 : Int)) ” &&
  “ ((Znth (n - 1) values (0 : Int)) ≠ 49) ” &&
  “ ((Znth (0 : Int) values (0 : Int)) ≠ 49) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) ,
forall (PreH1 : ((Znth (n - 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  (NoAdjacentOnesBefore values (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) ,
forall (PreH1 : ((Znth (n - 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  ((Znth (n - 1) values (0 : Int)) ≠ 49)

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) ,
forall (PreH1 : ((Znth (n - 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  ((Znth (0 : Int) values (0 : Int)) ≠ 49)

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH7 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH8 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49))) ” &&
  “ ((Znth (0 : Int) values (0 : Int)) ≠ 49) ” &&
  “ ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ (NoAdjacentOnesBefore values (i + 1)) ”
  &&  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH7 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH8 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (NoAdjacentOnesBefore values i)) ,
  TT && emp 
|--
  “ (NoAdjacentOnesBefore values (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH7 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH8 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (NoAdjacentOnesBefore values i)) ,
  (NoAdjacentOnesBefore values (i + 1))

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth (i + 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH8 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH9 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49))) ” &&
  “ ((Znth (0 : Int) values (0 : Int)) ≠ 49) ” &&
  “ ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ (NoAdjacentOnesBefore values (i + 1)) ”
  &&  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth (i + 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH8 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH9 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (NoAdjacentOnesBefore values i)) ,
  TT && emp 
|--
  “ (NoAdjacentOnesBefore values (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth (i + 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH8 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH9 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (NoAdjacentOnesBefore values i)) ,
  (NoAdjacentOnesBefore values (i + 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH6 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH7 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (Spec values (0 : Int)) ”
  &&  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH6 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH7 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (NoAdjacentOnesBefore values i)) ,
  TT && emp 
|--
  “ (Spec values (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH6 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH7 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (NoAdjacentOnesBefore values i)) ,
  (Spec values (0 : Int))

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth (i + 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH8 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH9 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (Spec values 1) ”
  &&  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth (i + 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH8 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH9 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (NoAdjacentOnesBefore values i)) ,
  TT && emp 
|--
  “ (Spec values 1) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth (i + 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH8 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH9 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (NoAdjacentOnesBefore values i)) ,
  (Spec values 1)

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (Spec values 1) ”
  &&  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (values : (List Int)) (n : Int) ,
forall (PreH1 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  TT && emp 
|--
  “ (Spec values 1) ”
  &&  emp
)

noncomputable def solver_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) ,
forall (PreH1 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  (Spec values 1)

noncomputable def solver_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (n - 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (Spec values 1) ”
  &&  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (values : (List Int)) (n : Int) ,
forall (PreH1 : ((Znth (n - 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  TT && emp 
|--
  “ (Spec values 1) ”
  &&  emp
)

noncomputable def solver_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) ,
forall (PreH1 : ((Znth (n - 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  (Spec values 1)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49))) ”
  &&  (((s + ((0 : Int) * sizeof(CHAR)))) # Char |-> ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (0 : Int) (0 : Int) (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49)))) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((Znth (0 : Int) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((Znth i values (0 : Int)) = 48) ∨ ((Znth i values (0 : Int)) = 49))) ”
  &&  (((s + ((n - 1) * sizeof(CHAR)))) # Char |-> ((Znth (n - 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (n - 1) (0 : Int) (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH6 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH7 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49))) ” &&
  “ ((Znth (0 : Int) values (0 : Int)) ≠ 49) ” &&
  “ ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (NoAdjacentOnesBefore values i) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (s : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49)))) (PreH7 : ((Znth (0 : Int) values (0 : Int)) ≠ 49)) (PreH8 : ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (NoAdjacentOnesBefore values i)) ,
  (charArray.full s (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((Znth i (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((Znth k values (0 : Int)) = 48) ∨ ((Znth k values (0 : Int)) = 49))) ” &&
  “ ((Znth (0 : Int) values (0 : Int)) ≠ 49) ” &&
  “ ((Znth (((@Zlength Int) (values)) - 1) values (0 : Int)) ≠ 49) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (NoAdjacentOnesBefore values i) ”
  &&  (((s + ((i + 1) * sizeof(CHAR)))) # Char |-> ((Znth (i + 1) (values ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (i + 1) (0 : Int) (n + 1) (values ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)
  proof_of_solver_return_wit_4 : solver_return_wit_4 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_goal
