import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P061_2042C_competitive_fishing_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def cmp_desc_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (va : Int) (vb : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vb >= va)) (PreH2 : (vb > va)) ,
  ((( &( "b" ) )) # Int |-> (vb))
  ** ((( &( "a" ) )) # Int |-> (va))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))
|--
  “ ((1 - (0 : Int)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (1 - (0 : Int))) ”

noncomputable def cmp_desc_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (va : Int) (vb : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vb < va)) (PreH2 : (vb <= va)) ,
  ((( &( "b" ) )) # Int |-> (vb))
  ** ((( &( "a" ) )) # Int |-> (va))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))
|--
  “ (((0 : Int) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) - 1)) ”

noncomputable def cmp_desc_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (va : Int) (vb : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vb >= va)) (PreH2 : (vb <= va)) ,
  ((( &( "b" ) )) # Int |-> (vb))
  ** ((( &( "a" ) )) # Int |-> (va))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))
|--
  “ (((0 : Int) - (0 : Int)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) - (0 : Int))) ”

noncomputable def cmp_desc_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (va : Int) (vb : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vb < va)) (PreH2 : (vb > va)) ,
  ((( &( "b" ) )) # Int |-> (vb))
  ** ((( &( "a" ) )) # Int |-> (va))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))
|--
  “ False ”

noncomputable def cmp_desc_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (va : Int) (vb : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vb >= va)) (PreH2 : (vb <= va)) ,
  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))
|--
  “ (vb = va) ” &&
  “ (((0 : Int) - (0 : Int)) = (0 : Int)) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))

noncomputable def cmp_desc_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (va : Int) (vb : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vb < va)) (PreH2 : (vb <= va)) ,
  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))
|--
  “ (vb < va) ” &&
  “ (((0 : Int) - 1) = (-1)) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))

noncomputable def cmp_desc_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (va : Int) (vb : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vb >= va)) (PreH2 : (vb > va)) ,
  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))
|--
  “ (vb > va) ” &&
  “ ((1 - (0 : Int)) = 1) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= ((@Zlength Int) (f)))) (PreH3 : (((@Zlength Int) (f)) <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH7 : (n = ((@Zlength Int) (f)))) ,
  ((( &( "sum" ) )) # Int |->_)
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "gain" ) )) # Ptr |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= ((@Zlength Int) (f)))) (PreH3 : (((@Zlength Int) (f)) <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH7 : (n = ((@Zlength Int) (f)))) ,
  ((( &( "sum" ) )) # Int |->_)
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "gain" ) )) # Ptr |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= ((@Zlength Int) (f)))) (PreH3 : (((@Zlength Int) (f)) <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH7 : (n = ((@Zlength Int) (f)))) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "sum" ) )) # Int |->_)
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "gain" ) )) # Ptr |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "sum" ) )) # Int |->_)
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "gain" ) )) # Ptr |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "sum" ) )) # Int |->_)
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "gain" ) )) # Ptr |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "sum" ) )) # Int |->_)
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "gain" ) )) # Ptr |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (f)))) (PreH2 : (((@Zlength Int) (f)) <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH6 : (n = ((@Zlength Int) (f)))) ,
  ((( &( "gain" ) )) # Ptr |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (f)))) (PreH2 : (((@Zlength Int) (f)) <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH6 : (n = ((@Zlength Int) (f)))) ,
  ((( &( "gain" ) )) # Ptr |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "sum" ) )) # Int |-> (1))
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "gain" ) )) # Ptr |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ ((n - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 2)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "sum" ) )) # Int |-> (1))
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "gain" ) )) # Ptr |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "sum" ) )) # Int |-> ((-1)))
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "gain" ) )) # Ptr |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ ((n - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 2)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "sum" ) )) # Int |-> ((-1)))
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "gain" ) )) # Ptr |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : ((-1) <= i)) (PreH8 : (i <= (n - 2))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH12 : (GainBuildState f (i + 1) built_gains sum)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.undef_seg gain (0 : Int) (i + 1))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH14 : (GainBuildState f (i + 1) built_gains sum)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  “ ((sum + (-1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + (-1))) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH14 : (GainBuildState f (i + 1) built_gains sum)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  “ ((sum + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Int) (f)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH13 : (GainBuildState f (i + 1) built_gains sum)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH14 : (GainBuildState f (i + 1) built_gains sum)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH14 : (GainBuildState f (i + 1) built_gains sum)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH14 : (GainBuildState f (i + 1) built_gains sum)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH14 : (GainBuildState f (i + 1) built_gains sum)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> ((sum + 1)))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH14 : (GainBuildState f (i + 1) built_gains sum)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> ((sum + 1)))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH14 : (GainBuildState f (i + 1) built_gains sum)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> ((sum + (-1))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH14 : (GainBuildState f (i + 1) built_gains sum)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> ((sum + (-1))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (canonical_gains : (List Int)) (sum : Int) (gain : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : (((@Zlength Int) (canonical_gains)) = (n - 1))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j canonical_gains (0 : Int))) ∧ ((Znth j canonical_gains (0 : Int)) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (GainBuildState f (0 : Int) canonical_gains sum)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.full gain (n - 1) canonical_gains)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (canonical_gains : (List Int)) (sum : Int) (gain : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : (((@Zlength Int) (canonical_gains)) = (n - 1))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j canonical_gains (0 : Int))) ∧ ((Znth j canonical_gains (0 : Int)) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (GainBuildState f (0 : Int) canonical_gains sum)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.full gain (n - 1) canonical_gains)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (sum : Int) (gain : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains)) ,
  ((( &( "cur" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.full gain (n - 1) sorted_gains)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (sum : Int) (gain : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains)) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.full gain (n - 1) sorted_gains)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (sum : Int) (gain : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains)) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.full gain (n - 1) sorted_gains)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (sum : Int) (gain : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |-> ((-1)))
  ** ((( &( "cur" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.full gain (n - 1) sorted_gains)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (ans = (-1))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : ((-40000000000) <= cur)) (PreH13 : (cur <= 40000000000)) (PreH14 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH16 : (PreparedGains f sorted_gains)) (PreH17 : (GainSearchState k sorted_gains i cur)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.full gain (n - 1) sorted_gains)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (ans = (-1))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : ((-40000000000) <= cur)) (PreH13 : (cur <= 40000000000)) (PreH14 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH16 : (PreparedGains f sorted_gains)) (PreH17 : (GainSearchState k sorted_gains i cur)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** (intArray.full gain (n - 1) sorted_gains)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Int) (f)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (ans = (-1))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : ((-40000000000) <= cur)) (PreH14 : (cur <= 40000000000)) (PreH15 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH17 : (PreparedGains f sorted_gains)) (PreH18 : (GainSearchState k sorted_gains i cur)) ,
  (intArray.full gain (n - 1) sorted_gains)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
|--
  “ ((cur + (Znth i sorted_gains (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cur + (Znth i sorted_gains (0 : Int)))) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : ((cur + (Znth i sorted_gains (0 : Int))) >= k)) (PreH2 : (i < (n - 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH18 : (PreparedGains f sorted_gains)) (PreH19 : (GainSearchState k sorted_gains i cur)) ,
  (intArray.full gain (n - 1) sorted_gains)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "cur" ) )) # Int64 |-> ((cur + (Znth i sorted_gains (0 : Int)))))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
|--
  “ ((i + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 2)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : ((cur + (Znth i sorted_gains (0 : Int))) >= k)) (PreH2 : (i < (n - 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH18 : (PreparedGains f sorted_gains)) (PreH19 : (GainSearchState k sorted_gains i cur)) ,
  (intArray.full gain (n - 1) sorted_gains)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "cur" ) )) # Int64 |-> ((cur + (Znth i sorted_gains (0 : Int)))))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : ((cur + (Znth i sorted_gains (0 : Int))) < k)) (PreH2 : (i < (n - 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH18 : (PreparedGains f sorted_gains)) (PreH19 : (GainSearchState k sorted_gains i cur)) ,
  (intArray.full gain (n - 1) sorted_gains)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "cur" ) )) # Int64 |-> ((cur + (Znth i sorted_gains (0 : Int)))))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : ((cur + (Znth i sorted_gains (0 : Int))) < k)) (PreH2 : (i < (n - 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH18 : (PreparedGains f sorted_gains)) (PreH19 : (GainSearchState k sorted_gains i cur)) ,
  (intArray.full gain (n - 1) sorted_gains)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "cur" ) )) # Int64 |-> ((cur + (Znth i sorted_gains (0 : Int)))))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_full retval (n - 1))
|--
  EX built_gains : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ ((-n) <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (built_gains)) = ((n - (n - 2)) - 2)) ” &&
  “ (GainBuildState f ((n - 2) + 1) built_gains 1) ”
  &&  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg retval (0 : Int) ((n - 2) + 1))
  ** (intArray.seg retval ((n - 2) + 1) (n - 1) built_gains)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  (intArray.undef_full retval (n - 1))
|--
  EX built_gains : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ ((-n) <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (built_gains)) = ((n - (n - 2)) - 2)) ” &&
  “ (GainBuildState f ((n - 2) + 1) built_gains 1) ”
  &&  (intArray.undef_seg retval (0 : Int) ((n - 2) + 1))
  ** (intArray.seg retval ((n - 2) + 1) (n - 1) built_gains)
)

noncomputable def solver_entail_wit_1_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_full retval (n - 1))
|--
  EX built_gains : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ ((-n) <= (-1)) ” &&
  “ ((-1) <= n) ” &&
  “ (((@Zlength Int) (built_gains)) = ((n - (n - 2)) - 2)) ” &&
  “ (GainBuildState f ((n - 2) + 1) built_gains (-1)) ”
  &&  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg retval (0 : Int) ((n - 2) + 1))
  ** (intArray.seg retval ((n - 2) + 1) (n - 1) built_gains)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  (intArray.undef_full retval (n - 1))
|--
  EX built_gains : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ ((-n) <= (-1)) ” &&
  “ ((-1) <= n) ” &&
  “ (((@Zlength Int) (built_gains)) = ((n - (n - 2)) - 2)) ” &&
  “ (GainBuildState f ((n - 2) + 1) built_gains (-1)) ”
  &&  (intArray.undef_seg retval (0 : Int) ((n - 2) + 1))
  ** (intArray.seg retval ((n - 2) + 1) (n - 1) built_gains)
)

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH14 : (GainBuildState f (i + 1) built_gains sum)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  EX built_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ ((-n) <= (sum + 1)) ” &&
  “ ((sum + 1) <= n) ” &&
  “ (((@Zlength Int) (built_gains_2)) = ((n - (i - 1)) - 2)) ” &&
  “ (GainBuildState f ((i - 1) + 1) built_gains_2 (sum + 1)) ”
  &&  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) ((i - 1) + 1))
  ** (intArray.seg gain ((i - 1) + 1) (n - 1) built_gains_2)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : (sum <= INT_MAX)) (PreH2 : (sum >= INT_MIN)) (PreH3 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : (i >= (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength Int) (f)) = n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH11 : ((-1) <= i)) (PreH12 : (i <= (n - 2))) (PreH13 : ((-n) <= sum)) (PreH14 : (sum <= n)) (PreH15 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH16 : (GainBuildState f (i + 1) built_gains sum)) ,
  (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  EX built_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ ((-n) <= (sum + 1)) ” &&
  “ ((sum + 1) <= n) ” &&
  “ (((@Zlength Int) (built_gains_2)) = ((n - (i - 1)) - 2)) ” &&
  “ (GainBuildState f ((i - 1) + 1) built_gains_2 (sum + 1)) ”
  &&  (intArray.seg gain ((i - 1) + 1) (n - 1) built_gains_2)
)

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH14 : (GainBuildState f (i + 1) built_gains sum)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  EX built_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ ((-n) <= (sum + (-1))) ” &&
  “ ((sum + (-1)) <= n) ” &&
  “ (((@Zlength Int) (built_gains_2)) = ((n - (i - 1)) - 2)) ” &&
  “ (GainBuildState f ((i - 1) + 1) built_gains_2 (sum + (-1))) ”
  &&  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) ((i - 1) + 1))
  ** (intArray.seg gain ((i - 1) + 1) (n - 1) built_gains_2)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : (sum <= INT_MAX)) (PreH2 : (sum >= INT_MIN)) (PreH3 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i >= (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength Int) (f)) = n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH11 : ((-1) <= i)) (PreH12 : (i <= (n - 2))) (PreH13 : ((-n) <= sum)) (PreH14 : (sum <= n)) (PreH15 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH16 : (GainBuildState f (i + 1) built_gains sum)) ,
  (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  EX built_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ ((-n) <= (sum + (-1))) ” &&
  “ ((sum + (-1)) <= n) ” &&
  “ (((@Zlength Int) (built_gains_2)) = ((n - (i - 1)) - 2)) ” &&
  “ (GainBuildState f ((i - 1) + 1) built_gains_2 (sum + (-1))) ”
  &&  (intArray.seg gain ((i - 1) + 1) (n - 1) built_gains_2)
)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Int) (f)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH13 : (GainBuildState f (i + 1) built_gains sum)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) (i + 1))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  EX canonical_gains : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ (((@Zlength Int) (canonical_gains)) = (n - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j canonical_gains (0 : Int))) ∧ ((Znth j canonical_gains (0 : Int)) <= n))) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ (GainBuildState f (0 : Int) canonical_gains sum) ”
  &&  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full gain (n - 1) canonical_gains)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Int) (f)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH13 : (GainBuildState f (i + 1) built_gains sum)) ,
  (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  EX canonical_gains : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ (((@Zlength Int) (canonical_gains)) = (n - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j canonical_gains (0 : Int))) ∧ ((Znth j canonical_gains (0 : Int)) <= n))) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ (GainBuildState f (0 : Int) canonical_gains sum) ”
  &&  (intArray.full gain (n - 1) canonical_gains)
)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (canonical_gains : (List Int)) (sum : Int) (gain : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation canonical_gains sorted)) (PreH2 : (decreasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = (n - 1))) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength Int) (f)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH10 : (((@Zlength Int) (canonical_gains)) = (n - 1))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j canonical_gains (0 : Int))) ∧ ((Znth j canonical_gains (0 : Int)) <= n)))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : (GainBuildState f (0 : Int) canonical_gains sum)) ,
(  (intArray.full gain (n - 1) sorted)
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_desc" ) ) (fun F =>
ALL va : Int,
ALL vb : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  ((“ (vb = va) ” &&
  “ (retval = (0 : Int)) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb)))
  ||
  (“ (vb < va) ” &&
  “ (retval = (-1)) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb)))
  ||
  (“ (vb > va) ” &&
  “ (retval = 1) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))))) F)))
|--
  EX sorted_gains : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ (((@Zlength Int) (sorted_gains)) = (n - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n))) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ (PreparedGains f sorted_gains) ”
  &&  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full gain (n - 1) sorted_gains)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (canonical_gains : (List Int)) (sum : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation canonical_gains sorted)) (PreH2 : (decreasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = (n - 1))) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength Int) (f)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH10 : (((@Zlength Int) (canonical_gains)) = (n - 1))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j canonical_gains (0 : Int))) ∧ ((Znth j canonical_gains (0 : Int)) <= n)))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : (GainBuildState f (0 : Int) canonical_gains sum)) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_desc" ) ) (fun F =>
ALL va : Int,
ALL vb : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  ((“ (vb = va) ” &&
  “ (retval = (0 : Int)) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb)))
  ||
  (“ (vb < va) ” &&
  “ (retval = (-1)) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb)))
  ||
  (“ (vb > va) ” &&
  “ (retval = 1) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))))) F)))
|--
  “ (PreparedGains f sorted) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= n))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (n : Int) (k : Int) (canonical_gains : (List Int)) (sum : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation canonical_gains sorted)) (PreH2 : (decreasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = (n - 1))) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength Int) (f)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH10 : (((@Zlength Int) (canonical_gains)) = (n - 1))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j canonical_gains (0 : Int))) ∧ ((Znth j canonical_gains (0 : Int)) <= n)))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : (GainBuildState f (0 : Int) canonical_gains sum)) ,
  (PreparedGains f sorted)

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (n : Int) (k : Int) (canonical_gains : (List Int)) (sum : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation canonical_gains sorted)) (PreH2 : (decreasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = (n - 1))) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength Int) (f)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH10 : (((@Zlength Int) (canonical_gains)) = (n - 1))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j canonical_gains (0 : Int))) ∧ ((Znth j canonical_gains (0 : Int)) <= n)))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : (GainBuildState f (0 : Int) canonical_gains sum)) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= n)))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (sum : Int) (gain : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full gain (n - 1) sorted_gains)
|--
  EX sorted_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((-1) = (-1)) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ ((-40000000000) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 40000000000) ” &&
  “ (((@Zlength Int) (sorted_gains_2)) = (n - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains_2 (0 : Int))) ∧ ((Znth j sorted_gains_2 (0 : Int)) <= n))) ” &&
  “ (PreparedGains f sorted_gains_2) ” &&
  “ (GainSearchState k sorted_gains_2 (0 : Int) (0 : Int)) ”
  &&  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full gain (n - 1) sorted_gains_2)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (sorted_gains : (List Int)) (sum : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains)) ,
  TT && emp 
|--
  “ (GainSearchState k sorted_gains (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (n : Int) (k : Int) (sorted_gains : (List Int)) (sum : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains)) ,
  (GainSearchState k sorted_gains (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : ((cur + (Znth i sorted_gains (0 : Int))) < k)) (PreH2 : (i < (n - 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH18 : (PreparedGains f sorted_gains)) (PreH19 : (GainSearchState k sorted_gains i cur)) ,
  (intArray.full gain (n - 1) sorted_gains)
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX sorted_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ (ans = (-1)) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ ((-40000000000) <= (cur + (Znth i sorted_gains (0 : Int)))) ” &&
  “ ((cur + (Znth i sorted_gains (0 : Int))) <= 40000000000) ” &&
  “ (((@Zlength Int) (sorted_gains_2)) = (n - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains_2 (0 : Int))) ∧ ((Znth j sorted_gains_2 (0 : Int)) <= n))) ” &&
  “ (PreparedGains f sorted_gains_2) ” &&
  “ (GainSearchState k sorted_gains_2 (i + 1) (cur + (Znth i sorted_gains (0 : Int)))) ”
  &&  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full gain (n - 1) sorted_gains_2)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i sorted_gains (0 : Int))) < k)) (PreH2 : (i < (n - 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH18 : (PreparedGains f sorted_gains)) (PreH19 : (GainSearchState k sorted_gains i cur)) ,
  TT && emp 
|--
  “ (GainSearchState k sorted_gains (i + 1) (cur + (Znth i sorted_gains (0 : Int)))) ” &&
  “ ((-40000000000) <= (cur + (Znth i sorted_gains (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i sorted_gains (0 : Int))) < k)) (PreH2 : (i < (n - 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH18 : (PreparedGains f sorted_gains)) (PreH19 : (GainSearchState k sorted_gains i cur)) ,
  (GainSearchState k sorted_gains (i + 1) (cur + (Znth i sorted_gains (0 : Int))))

noncomputable def solver_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i sorted_gains (0 : Int))) < k)) (PreH2 : (i < (n - 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH18 : (PreparedGains f sorted_gains)) (PreH19 : (GainSearchState k sorted_gains i cur)) ,
  ((-40000000000) <= (cur + (Znth i sorted_gains (0 : Int))))

noncomputable def solver_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Int) (f)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (ans = (-1))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : ((-40000000000) <= cur)) (PreH14 : (cur <= 40000000000)) (PreH15 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH17 : (PreparedGains f sorted_gains)) (PreH18 : (GainSearchState k sorted_gains i cur)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full gain (n - 1) sorted_gains)
|--
  EX sorted_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= ans) ” &&
  “ (ans <= n) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ ((-40000000000) <= cur) ” &&
  “ (cur <= 40000000000) ” &&
  “ (((@Zlength Int) (sorted_gains_2)) = (n - 1)) ” &&
  “ (PreparedGains f sorted_gains_2) ” &&
  “ (FishingSearchResult k f sorted_gains_2 ans) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.Spec  k f ans) ”
  &&  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full gain ((@Zlength Int) (sorted_gains_2)) sorted_gains_2)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Int) (f)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (ans = (-1))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : ((-40000000000) <= cur)) (PreH14 : (cur <= 40000000000)) (PreH15 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH17 : (PreparedGains f sorted_gains)) (PreH18 : (GainSearchState k sorted_gains i cur)) ,
  (intArray.full gain (n - 1) sorted_gains)
|--
  EX sorted_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= ans) ” &&
  “ (ans <= n) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ ((-40000000000) <= cur) ” &&
  “ (cur <= 40000000000) ” &&
  “ (((@Zlength Int) (sorted_gains_2)) = (n - 1)) ” &&
  “ (PreparedGains f sorted_gains_2) ” &&
  “ (FishingSearchResult k f sorted_gains_2 ans) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.Spec  k f ans) ”
  &&  (intArray.full gain ((@Zlength Int) (sorted_gains_2)) sorted_gains_2)
)

noncomputable def solver_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : ((cur + (Znth i sorted_gains (0 : Int))) >= k)) (PreH2 : (i < (n - 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH18 : (PreparedGains f sorted_gains)) (PreH19 : (GainSearchState k sorted_gains i cur)) ,
  (intArray.full gain (n - 1) sorted_gains)
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX sorted_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (i + 2)) ” &&
  “ ((i + 2) <= n) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ ((-40000000000) <= (cur + (Znth i sorted_gains (0 : Int)))) ” &&
  “ ((cur + (Znth i sorted_gains (0 : Int))) <= 40000000000) ” &&
  “ (((@Zlength Int) (sorted_gains_2)) = (n - 1)) ” &&
  “ (PreparedGains f sorted_gains_2) ” &&
  “ (FishingSearchResult k f sorted_gains_2 (i + 2)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.Spec  k f (i + 2)) ”
  &&  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full gain ((@Zlength Int) (sorted_gains_2)) sorted_gains_2)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : ((cur + (Znth i sorted_gains (0 : Int))) >= k)) (PreH2 : (i < (n - 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH18 : (PreparedGains f sorted_gains)) (PreH19 : (GainSearchState k sorted_gains i cur)) ,
  (intArray.full gain (n - 1) sorted_gains)
|--
  EX sorted_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (i + 2)) ” &&
  “ ((i + 2) <= n) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ ((-40000000000) <= (cur + (Znth i sorted_gains (0 : Int)))) ” &&
  “ ((cur + (Znth i sorted_gains (0 : Int))) <= 40000000000) ” &&
  “ (((@Zlength Int) (sorted_gains_2)) = (n - 1)) ” &&
  “ (PreparedGains f sorted_gains_2) ” &&
  “ (FishingSearchResult k f sorted_gains_2 (i + 2)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.Spec  k f (i + 2)) ”
  &&  (intArray.full gain ((@Zlength Int) (sorted_gains_2)) sorted_gains_2)
)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (ans : Int) (sum : Int) (cur : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : ((-1) <= ans)) (PreH8 : (ans <= n)) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : ((-40000000000) <= cur)) (PreH12 : (cur <= 40000000000)) (PreH13 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH14 : (PreparedGains f sorted_gains)) (PreH15 : (FishingSearchResult k f sorted_gains ans)) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.Spec  k f ans)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.Spec  k f ans) ”
  &&  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= ((@Zlength Int) (f)))) (PreH3 : (((@Zlength Int) (f)) <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH7 : (n = ((@Zlength Int) (f)))) ,
  (intArray.undef_full retval (n - 1))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (f))) ” &&
  “ (((@Zlength Int) (f)) <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (f))) ”
  &&  (((s + ((n - 1) * sizeof(CHAR)))) # Char |-> ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (n - 1) (0 : Int) (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_full retval (n - 1))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (f)))) (PreH2 : (((@Zlength Int) (f)) <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH6 : (n = ((@Zlength Int) (f)))) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= (n - 1)) ” &&
  “ (((n - 1) * sizeof(INT)) = ((n - 1) * sizeof(INT))) ” &&
  “ (2 <= ((@Zlength Int) (f))) ” &&
  “ (((@Zlength Int) (f)) <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (f))) ”
  &&  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Int) (f)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH13 : (GainBuildState f (i + 1) built_gains sum)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) (i + 1))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  “ (i >= (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= i) ” &&
  “ (i <= (n - 2)) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ (((@Zlength Int) (built_gains)) = ((n - i) - 2)) ” &&
  “ (GainBuildState f (i + 1) built_gains sum) ”
  &&  (((gain + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i gain i (0 : Int) (i + 1))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Int) (f)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH13 : (GainBuildState f (i + 1) built_gains sum)) ,
  (intArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)
|--
  “ (i >= (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= i) ” &&
  “ (i <= (n - 2)) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ (((@Zlength Int) (built_gains)) = ((n - i) - 2)) ” &&
  “ (GainBuildState f (i + 1) built_gains sum) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** (intArray.seg gain (i + 1) (n - 1) built_gains)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (canonical_gains : (List Int)) (sum : Int) (gain : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : (((@Zlength Int) (canonical_gains)) = (n - 1))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j canonical_gains (0 : Int))) ∧ ((Znth j canonical_gains (0 : Int)) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (GainBuildState f (0 : Int) canonical_gains sum)) ,
(  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full gain (n - 1) canonical_gains) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_desc" ) ) (fun F =>
ALL va : Int,
ALL vb : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  ((“ (vb = va) ” &&
  “ (retval = (0 : Int)) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb)))
  ||
  (“ (vb < va) ” &&
  “ (retval = (-1)) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb)))
  ||
  (“ (vb > va) ” &&
  “ (retval = 1) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))))) F)))
|--
(  “ ((n - 1) = ((@Zlength Int) (canonical_gains))) ” &&
  “ (sizeof(INT) = sizeof(INT)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ (((@Zlength Int) (canonical_gains)) = (n - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j canonical_gains (0 : Int))) ∧ ((Znth j canonical_gains (0 : Int)) <= n))) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ (GainBuildState f (0 : Int) canonical_gains sum) ”
  &&  (intArray.full gain (n - 1) canonical_gains)
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_desc" ) ) (fun F =>
ALL va : Int,
ALL vb : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  ((“ (vb = va) ” &&
  “ (retval = (0 : Int)) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb)))
  ||
  (“ (vb < va) ” &&
  “ (retval = (-1)) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb)))
  ||
  (“ (vb > va) ” &&
  “ (retval = 1) ”
  &&  ((x) # Int |-> (va))
  ** ((y) # Int |-> (vb))))) F)))

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Int) (f)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (ans = (-1))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : ((-40000000000) <= cur)) (PreH14 : (cur <= 40000000000)) (PreH15 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH17 : (PreparedGains f sorted_gains)) (PreH18 : (GainSearchState k sorted_gains i cur)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full gain (n - 1) sorted_gains)
|--
  “ (i < (n - 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (ans = (-1)) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ ((-40000000000) <= cur) ” &&
  “ (cur <= 40000000000) ” &&
  “ (((@Zlength Int) (sorted_gains)) = (n - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n))) ” &&
  “ (PreparedGains f sorted_gains) ” &&
  “ (GainSearchState k sorted_gains i cur) ”
  &&  (((gain + (i * sizeof(INT)))) # Int |-> ((Znth i sorted_gains (0 : Int))))
  ** (intArray.missing_i gain i (0 : Int) (n - 1) sorted_gains)
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : ((-1) <= ans)) (PreH8 : (ans <= n)) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : ((-40000000000) <= cur)) (PreH12 : (cur <= 40000000000)) (PreH13 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH14 : (PreparedGains f sorted_gains)) (PreH15 : (FishingSearchResult k f sorted_gains ans)) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.Spec  k f ans)) ,
  (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full gain ((@Zlength Int) (sorted_gains)) sorted_gains)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= ans) ” &&
  “ (ans <= n) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ ((-40000000000) <= cur) ” &&
  “ (cur <= 40000000000) ” &&
  “ (((@Zlength Int) (sorted_gains)) = (n - 1)) ” &&
  “ (PreparedGains f sorted_gains) ” &&
  “ (FishingSearchResult k f sorted_gains ans) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.Spec  k f ans) ”
  &&  (intArray.full gain ((@Zlength Int) (sorted_gains)) sorted_gains)
  ** (charArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_cmp_desc_safety_wit_1 : cmp_desc_safety_wit_1 (programVariables := programVariables)
  proof_of_cmp_desc_safety_wit_2 : cmp_desc_safety_wit_2 (programVariables := programVariables)
  proof_of_cmp_desc_safety_wit_3 : cmp_desc_safety_wit_3 (programVariables := programVariables)
  proof_of_cmp_desc_safety_wit_4 : cmp_desc_safety_wit_4 (programVariables := programVariables)
  proof_of_cmp_desc_return_wit_1 : cmp_desc_return_wit_1 (programVariables := programVariables)
  proof_of_cmp_desc_return_wit_2 : cmp_desc_return_wit_2 (programVariables := programVariables)
  proof_of_cmp_desc_return_wit_3 : cmp_desc_return_wit_3 (programVariables := programVariables)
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
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_1_1 : solver_entail_wit_1_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_1_2 : solver_entail_wit_1_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_goal
