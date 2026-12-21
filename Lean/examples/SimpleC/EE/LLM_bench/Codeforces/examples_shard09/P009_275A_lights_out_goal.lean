import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_lib
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P009_275A_lights_out_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.undef_full out 3 3)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.undef_full out 3 3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.undef_full out 3 3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.undef_full out 3 3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.undef_full out 3 3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.undef_full out 3 3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  (intArray.full ( &( "di" ) ) 5 ((0 : Int) :: ((-1) :: (1 :: ((@repeat_Z Int) ((0 : Int)) (2))))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.undef_full out 3 3)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  (intArray.full ( &( "di" ) ) 5 ((0 : Int) :: ((-1) :: (1 :: ((@repeat_Z Int) ((0 : Int)) (2))))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.undef_full out 3 3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  (intArray.full ( &( "di" ) ) 5 ((0 : Int) :: ((-1) :: (1 :: ((@repeat_Z Int) ((0 : Int)) (2))))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.undef_full out 3 3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  (intArray.full ( &( "di" ) ) 5 ((0 : Int) :: ((-1) :: (1 :: ((@repeat_Z Int) ((0 : Int)) (2))))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.undef_full out 3 3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  (intArray.full ( &( "di" ) ) 5 ((0 : Int) :: ((-1) :: (1 :: ((@repeat_Z Int) ((0 : Int)) (2))))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.undef_full out 3 3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  (intArray.full ( &( "di" ) ) 5 ((0 : Int) :: ((-1) :: (1 :: ((@repeat_Z Int) ((0 : Int)) (2))))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.undef_full out 3 3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) ((0 : Int))))
  ** (intArray.full ( &( "dj" ) ) 5 (((@repeat_Z Int) ((0 : Int)) (3)) ++ ((-1) :: (1 :: (@List.nil Int)))))
  ** (intArray.full ( &( "di" ) ) 5 ((0 : Int) :: ((-1) :: (1 :: ((@repeat_Z Int) ((0 : Int)) (2))))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray2.full press 3 3 g)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH3 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= 3)) ,
  ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) ((3 * i))))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= 3)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) ((3 * i))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH3 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < 3)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 3)) ,
  ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= 3)) ,
  ((( &( "tog" ) )) # Int |->_)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= 3)) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "tog" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH3 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < 3)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j < 3)) (PreH8 : ((0 : Int) <= d)) (PreH9 : (d <= 5)) (PreH10 : ((0 : Int) <= tog)) (PreH11 : (tog <= 500)) (PreH12 : (TogglePrefix g i j d tog)) ,
  ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (5 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 5) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (d < 5)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < 3)) (PreH9 : ((0 : Int) <= d)) (PreH10 : (d <= 5)) (PreH11 : ((0 : Int) <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** ((( &( "nj" ) )) # Int |->_)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |-> ((i + (Znth d lights_di (0 : Int)))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((j + (Znth d lights_dj (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + (Znth d lights_dj (0 : Int)))) ”
) ∨
(
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (d < 5)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < 3)) (PreH9 : ((0 : Int) <= d)) (PreH10 : (d <= 5)) (PreH11 : ((0 : Int) <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** ((( &( "nj" ) )) # Int |->_)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |-> ((i + (Znth d lights_di (0 : Int)))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((j + (Znth d lights_dj (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + (Znth d lights_dj (0 : Int)))) ”
)

noncomputable def solver_safety_wit_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (d < 5)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < 3)) (PreH9 : ((0 : Int) <= d)) (PreH10 : (d <= 5)) (PreH11 : ((0 : Int) <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** ((( &( "nj" ) )) # Int |->_)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |-> ((i + (Znth d lights_di (0 : Int)))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((j + (Znth d lights_dj (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_20_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (d < 5)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < 3)) (PreH9 : ((0 : Int) <= d)) (PreH10 : (d <= 5)) (PreH11 : ((0 : Int) <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** ((( &( "nj" ) )) # Int |->_)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |-> ((i + (Znth d lights_di (0 : Int)))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((INT_MIN) <= (j + (Znth d lights_dj (0 : Int)))) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (d < 5)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < 3)) (PreH9 : ((0 : Int) <= d)) (PreH10 : (d <= 5)) (PreH11 : ((0 : Int) <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |->_)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((i + (Znth d lights_di (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + (Znth d lights_di (0 : Int)))) ”
) ∨
(
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (d < 5)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < 3)) (PreH9 : ((0 : Int) <= d)) (PreH10 : (d <= 5)) (PreH11 : ((0 : Int) <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |->_)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((i + (Znth d lights_di (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + (Znth d lights_di (0 : Int)))) ”
)

noncomputable def solver_safety_wit_21_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (d < 5)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < 3)) (PreH9 : ((0 : Int) <= d)) (PreH10 : (d <= 5)) (PreH11 : ((0 : Int) <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |->_)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((i + (Znth d lights_di (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_21_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (d < 5)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < 3)) (PreH9 : ((0 : Int) <= d)) (PreH10 : (d <= 5)) (PreH11 : ((0 : Int) <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |->_)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((INT_MIN) <= (i + (Znth d lights_di (0 : Int)))) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (d < 5)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < 3)) (PreH9 : ((0 : Int) <= d)) (PreH10 : (d <= 5)) (PreH11 : ((0 : Int) <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** ((( &( "nj" ) )) # Int |-> ((j + (Znth d lights_dj (0 : Int)))))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |-> ((i + (Znth d lights_di (0 : Int)))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH2 : (d < 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** ((( &( "nj" ) )) # Int |-> ((j + (Znth d lights_dj (0 : Int)))))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |-> ((i + (Znth d lights_di (0 : Int)))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH2 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH3 : (d < 5)) (PreH4 : (((@Zlength (List Int)) (g)) = 3)) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH6 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < 3)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= 5)) (PreH13 : ((0 : Int) <= tog)) (PreH14 : (tog <= 500)) (PreH15 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** ((( &( "nj" ) )) # Int |-> ((j + (Znth d lights_dj (0 : Int)))))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |-> ((i + (Znth d lights_di (0 : Int)))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH2 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH3 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH4 : (d < 5)) (PreH5 : (((@Zlength (List Int)) (g)) = 3)) (PreH6 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < 3)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j < 3)) (PreH12 : ((0 : Int) <= d)) (PreH13 : (d <= 5)) (PreH14 : ((0 : Int) <= tog)) (PreH15 : (tog <= 500)) (PreH16 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** ((( &( "nj" ) )) # Int |-> ((j + (Znth d lights_dj (0 : Int)))))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |-> ((i + (Znth d lights_di (0 : Int)))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  (intArray2.full press 3 3 g)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** ((( &( "nj" ) )) # Int |-> ((j + (Znth d lights_dj (0 : Int)))))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |-> ((i + (Znth d lights_di (0 : Int)))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int))))) ”
) ∨
(
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  (intArray2.full press 3 3 g)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** ((( &( "nj" ) )) # Int |-> ((j + (Znth d lights_dj (0 : Int)))))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |-> ((i + (Znth d lights_di (0 : Int)))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int))))) ”
)

noncomputable def solver_safety_wit_26_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  (intArray2.full press 3 3 g)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** ((( &( "nj" ) )) # Int |-> ((j + (Znth d lights_dj (0 : Int)))))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |-> ((i + (Znth d lights_di (0 : Int)))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int)))) <= INT_MAX) ”

noncomputable def solver_safety_wit_26_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  (intArray2.full press 3 3 g)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** ((( &( "nj" ) )) # Int |-> ((j + (Znth d lights_dj (0 : Int)))))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "ni" ) )) # Int |-> ((i + (Znth d lights_di (0 : Int)))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((INT_MIN) <= (tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int))))) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  (intArray2.full press 3 3 g)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> ((tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int))))))
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((d + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d + 1)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  (intArray2.full press 3 3 g)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> ((tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int))))))
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < (0 : Int))) (PreH2 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH3 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH4 : (d < 5)) (PreH5 : (((@Zlength (List Int)) (g)) = 3)) (PreH6 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < 3)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j < 3)) (PreH12 : ((0 : Int) <= d)) (PreH13 : (d <= 5)) (PreH14 : ((0 : Int) <= tog)) (PreH15 : (tog <= 500)) (PreH16 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((d + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d + 1)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < (0 : Int))) (PreH2 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH3 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH4 : (d < 5)) (PreH5 : (((@Zlength (List Int)) (g)) = 3)) (PreH6 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < 3)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j < 3)) (PreH12 : ((0 : Int) <= d)) (PreH13 : (d <= 5)) (PreH14 : ((0 : Int) <= tog)) (PreH15 : (tog <= 500)) (PreH16 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + (Znth d lights_di (0 : Int))) < (0 : Int))) (PreH2 : (d < 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((d + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d + 1)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + (Znth d lights_di (0 : Int))) < (0 : Int))) (PreH2 : (d < 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + (Znth d lights_di (0 : Int))) >= 3)) (PreH2 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH3 : (d < 5)) (PreH4 : (((@Zlength (List Int)) (g)) = 3)) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH6 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < 3)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= 5)) (PreH13 : ((0 : Int) <= tog)) (PreH14 : (tog <= 500)) (PreH15 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((d + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d + 1)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + (Znth d lights_di (0 : Int))) >= 3)) (PreH2 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH3 : (d < 5)) (PreH4 : (((@Zlength (List Int)) (g)) = 3)) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH6 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < 3)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= 5)) (PreH13 : ((0 : Int) <= tog)) (PreH14 : (tog <= 500)) (PreH15 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) >= 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((d + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) >= 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (d >= 5)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < 3)) (PreH9 : ((0 : Int) <= d)) (PreH10 : (d <= 5)) (PreH11 : ((0 : Int) <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog)) ,
  ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((tog ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (d >= 5)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < 3)) (PreH9 : ((0 : Int) <= d)) (PreH10 : (d <= 5)) (PreH11 : ((0 : Int) <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog)) ,
  ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (d >= 5)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < 3)) (PreH9 : ((0 : Int) <= d)) (PreH10 : (d <= 5)) (PreH11 : ((0 : Int) <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog)) ,
  ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "tog" ) )) # Int |-> (tog))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= 3)) ,
  ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= 3)) ,
  ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : ((Z.rem tog 2) ≠ (0 : Int))) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray2.mixed_full out 3 3 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) ((0 : Int)))) ((Znth i (staged_output (g) (((3 * i) + j))) __default_2)))) ((staged_output (g) (((3 * i) + j))))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : ((Z.rem tog 2) ≠ (0 : Int))) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray2.mixed_full out 3 3 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) ((0 : Int)))) ((Znth i (staged_output (g) (((3 * i) + j))) __default_2)))) ((staged_output (g) (((3 * i) + j))))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : ((Z.rem tog 2) = (0 : Int))) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray2.mixed_full out 3 3 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (1))) ((Znth i (staged_output (g) (((3 * i) + j))) __default_2)))) ((staged_output (g) (((3 * i) + j))))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : ((Z.rem tog 2) = (0 : Int))) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray2.mixed_full out 3 3 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (1))) ((Znth i (staged_output (g) (((3 * i) + j))) __default_2)))) ((staged_output (g) (((3 * i) + j))))))
  ** ((( &( "press" ) )) # Ptr |-> (press))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  (intArray2.mixed_full out 3 3 (staged_output (g) ((0 : Int))))
  ** (intArray.full ( &( "dj" ) ) 5 (((@repeat_Z Int) ((0 : Int)) (3)) ++ ((-1) :: (1 :: (@List.nil Int)))))
  ** (intArray.full ( &( "di" ) ) 5 ((0 : Int) :: ((-1) :: (1 :: ((@repeat_Z Int) ((0 : Int)) (2))))))
  ** (intArray2.full press 3 3 g)
|--
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 3) ”
  &&  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) ((3 * (0 : Int)))))
) ∨
(
forall (g : (List (List Int))) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  (intArray2.mixed_full out 3 3 (staged_output (g) ((0 : Int))))
|--
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((((@repeat_Z Int) ((0 : Int)) (3)) ++ ((-1) :: (1 :: (@List.nil Int)))) = lights_dj) ” &&
  “ (((0 : Int) :: ((-1) :: (1 :: ((@repeat_Z Int) ((0 : Int)) (2))))) = lights_di) ”
  &&  (intArray2.mixed_full out 3 3 (staged_output (g) ((3 * (0 : Int)))))
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  (intArray2.mixed_full out 3 3 (staged_output (g) ((0 : Int))))
|--
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ”

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  (intArray2.mixed_full out 3 3 (staged_output (g) ((0 : Int))))
|--
  “ ((((@repeat_Z Int) ((0 : Int)) (3)) ++ ((-1) :: (1 :: (@List.nil Int)))) = lights_dj) ”

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  (intArray2.mixed_full out 3 3 (staged_output (g) ((0 : Int))))
|--
  “ (((0 : Int) :: ((-1) :: (1 :: ((@repeat_Z Int) ((0 : Int)) (2))))) = lights_di) ”

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  (intArray2.mixed_full out 3 3 (staged_output (g) ((0 : Int))))
|--
  (intArray2.mixed_full out 3 3 (staged_output (g) ((3 * (0 : Int)))))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= 3)) ,
  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) ((3 * i))))
|--
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 3) ”
  &&  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + (0 : Int)))))
) ∨
(
forall (g : (List (List Int))) (out : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= 3)) ,
  (intArray2.mixed_full out 3 3 (staged_output (g) ((3 * i))))
|--
  (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + (0 : Int)))))
)

noncomputable def solver_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (out : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= 3)) ,
  (intArray2.mixed_full out 3 3 (staged_output (g) ((3 * i))))
|--
  (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + (0 : Int)))))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= 3)) ,
  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 3) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 5) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 500) ” &&
  “ (TogglePrefix g i j (0 : Int) (0 : Int)) ”
  &&  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
) ∨
(
forall (g : (List (List Int))) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= 3)) ,
  TT && emp 
|--
  “ (TogglePrefix g i j (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= 3)) ,
  (TogglePrefix g i j (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  (intArray2.full press 3 3 g)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 3) ” &&
  “ ((0 : Int) <= (d + 1)) ” &&
  “ ((d + 1) <= 5) ” &&
  “ ((0 : Int) <= (tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int))))) ” &&
  “ ((tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int)))) <= 500) ” &&
  “ (TogglePrefix g i j (d + 1) (tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int))))) ”
  &&  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
) ∨
(
forall (g : (List (List Int))) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  TT && emp 
|--
  “ (TogglePrefix g i j (d + 1) (tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int))))) ” &&
  “ ((tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int)))) <= 500) ” &&
  “ ((0 : Int) <= (tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  (TogglePrefix g i j (d + 1) (tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int)))))

noncomputable def solver_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  ((tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int)))) <= 500)

noncomputable def solver_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  ((0 : Int) <= (tog + ((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int)))))

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < (0 : Int))) (PreH2 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH3 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH4 : (d < 5)) (PreH5 : (((@Zlength (List Int)) (g)) = 3)) (PreH6 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < 3)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j < 3)) (PreH12 : ((0 : Int) <= d)) (PreH13 : (d <= 5)) (PreH14 : ((0 : Int) <= tog)) (PreH15 : (tog <= 500)) (PreH16 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 3) ” &&
  “ ((0 : Int) <= (d + 1)) ” &&
  “ ((d + 1) <= 5) ” &&
  “ ((0 : Int) <= tog) ” &&
  “ (tog <= 500) ” &&
  “ (TogglePrefix g i j (d + 1) tog) ”
  &&  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
) ∨
(
forall (g : (List (List Int))) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < (0 : Int))) (PreH2 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH3 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH4 : (d < 5)) (PreH5 : (((@Zlength (List Int)) (g)) = 3)) (PreH6 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < 3)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j < 3)) (PreH12 : ((0 : Int) <= d)) (PreH13 : (d <= 5)) (PreH14 : ((0 : Int) <= tog)) (PreH15 : (tog <= 500)) (PreH16 : (TogglePrefix g i j d tog)) ,
  TT && emp 
|--
  “ (TogglePrefix g i j (d + 1) tog) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < (0 : Int))) (PreH2 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH3 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH4 : (d < 5)) (PreH5 : (((@Zlength (List Int)) (g)) = 3)) (PreH6 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < 3)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j < 3)) (PreH12 : ((0 : Int) <= d)) (PreH13 : (d <= 5)) (PreH14 : ((0 : Int) <= tog)) (PreH15 : (tog <= 500)) (PreH16 : (TogglePrefix g i j d tog)) ,
  (TogglePrefix g i j (d + 1) tog)

noncomputable def solver_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + (Znth d lights_di (0 : Int))) < (0 : Int))) (PreH2 : (d < 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 3) ” &&
  “ ((0 : Int) <= (d + 1)) ” &&
  “ ((d + 1) <= 5) ” &&
  “ ((0 : Int) <= tog) ” &&
  “ (tog <= 500) ” &&
  “ (TogglePrefix g i j (d + 1) tog) ”
  &&  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
) ∨
(
forall (g : (List (List Int))) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + (Znth d lights_di (0 : Int))) < (0 : Int))) (PreH2 : (d < 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  TT && emp 
|--
  “ (TogglePrefix g i j (d + 1) tog) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + (Znth d lights_di (0 : Int))) < (0 : Int))) (PreH2 : (d < 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (TogglePrefix g i j (d + 1) tog)

noncomputable def solver_entail_wit_4_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + (Znth d lights_di (0 : Int))) >= 3)) (PreH2 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH3 : (d < 5)) (PreH4 : (((@Zlength (List Int)) (g)) = 3)) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH6 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < 3)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= 5)) (PreH13 : ((0 : Int) <= tog)) (PreH14 : (tog <= 500)) (PreH15 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 3) ” &&
  “ ((0 : Int) <= (d + 1)) ” &&
  “ ((d + 1) <= 5) ” &&
  “ ((0 : Int) <= tog) ” &&
  “ (tog <= 500) ” &&
  “ (TogglePrefix g i j (d + 1) tog) ”
  &&  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
) ∨
(
forall (g : (List (List Int))) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + (Znth d lights_di (0 : Int))) >= 3)) (PreH2 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH3 : (d < 5)) (PreH4 : (((@Zlength (List Int)) (g)) = 3)) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH6 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < 3)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= 5)) (PreH13 : ((0 : Int) <= tog)) (PreH14 : (tog <= 500)) (PreH15 : (TogglePrefix g i j d tog)) ,
  TT && emp 
|--
  “ (TogglePrefix g i j (d + 1) tog) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((i + (Znth d lights_di (0 : Int))) >= 3)) (PreH2 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH3 : (d < 5)) (PreH4 : (((@Zlength (List Int)) (g)) = 3)) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH6 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < 3)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= 5)) (PreH13 : ((0 : Int) <= tog)) (PreH14 : (tog <= 500)) (PreH15 : (TogglePrefix g i j d tog)) ,
  (TogglePrefix g i j (d + 1) tog)

noncomputable def solver_entail_wit_4_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) >= 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 3) ” &&
  “ ((0 : Int) <= (d + 1)) ” &&
  “ ((d + 1) <= 5) ” &&
  “ ((0 : Int) <= tog) ” &&
  “ (tog <= 500) ” &&
  “ (TogglePrefix g i j (d + 1) tog) ”
  &&  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
) ∨
(
forall (g : (List (List Int))) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) >= 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  TT && emp 
|--
  “ (TogglePrefix g i j (d + 1) tog) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) >= 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  (TogglePrefix g i j (d + 1) tog)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= 3)) ,
  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= 3) ”
  &&  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) ((3 * (i + 1)))))
) ∨
(
forall (g : (List (List Int))) (out : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= 3)) ,
  (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  (intArray2.mixed_full out 3 3 (staged_output (g) ((3 * (i + 1)))))
)

noncomputable def solver_entail_wit_5_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (out : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= 3)) ,
  (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  (intArray2.mixed_full out 3 3 (staged_output (g) ((3 * (i + 1)))))

noncomputable def solver_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : ((Z.rem tog 2) ≠ (0 : Int))) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray2.mixed_full out 3 3 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) ((0 : Int)))) ((Znth i (staged_output (g) (((3 * i) + j))) __default_2)))) ((staged_output (g) (((3 * i) + j))))))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
|--
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= 3) ”
  &&  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + (j + 1)))))
) ∨
(
forall (g : (List (List Int))) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : ((Z.rem tog 2) ≠ (0 : Int))) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray2.mixed_full out 3 3 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) ((0 : Int)))) ((Znth i (staged_output (g) (((3 * i) + j))) __default_2)))) ((staged_output (g) (((3 * i) + j))))))
|--
  (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + (j + 1)))))
)

noncomputable def solver_entail_wit_6_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : ((Z.rem tog 2) ≠ (0 : Int))) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray2.mixed_full out 3 3 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) ((0 : Int)))) ((Znth i (staged_output (g) (((3 * i) + j))) __default_2)))) ((staged_output (g) (((3 * i) + j))))))
|--
  (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + (j + 1)))))

noncomputable def solver_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : ((Z.rem tog 2) = (0 : Int))) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray2.mixed_full out 3 3 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (1))) ((Znth i (staged_output (g) (((3 * i) + j))) __default_2)))) ((staged_output (g) (((3 * i) + j))))))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
|--
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= 3) ”
  &&  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + (j + 1)))))
) ∨
(
forall (g : (List (List Int))) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : ((Z.rem tog 2) = (0 : Int))) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray2.mixed_full out 3 3 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (1))) ((Znth i (staged_output (g) (((3 * i) + j))) __default_2)))) ((staged_output (g) (((3 * i) + j))))))
|--
  (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + (j + 1)))))
)

noncomputable def solver_entail_wit_6_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : ((Z.rem tog 2) = (0 : Int))) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray2.mixed_full out 3 3 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (1))) ((Znth i (staged_output (g) (((3 * i) + j))) __default_2)))) ((staged_output (g) (((3 * i) + j))))))
|--
  (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + (j + 1)))))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= 3)) ,
  (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) ((3 * i))))
|--
  EX out_spec : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_lib.Spec  g out_spec) ”
  &&  (intArray2.full press 3 3 g)
  ** (intArray2.full out 3 3 out_spec)
) ∨
(
forall (g : (List (List Int))) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= 3)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= 3)) ,
  TT && emp 
|--
  EX out_spec : (List (List Int)),
  “ ((staged_output (g) ((3 * i))) = ( SimpleC.EE.LLM_bench.Codeforces.Array2.some_rows  (out_spec))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_lib.Spec  g out_spec) ”
  &&  emp
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (List Int)) (g)) = 3)) (PreH2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100))))) ,
  (intArray.full ( &( "dj" ) ) 5 (((@repeat_Z Int) ((0 : Int)) (3)) ++ ((-1) :: (1 :: (@List.nil Int)))))
  ** (intArray.full ( &( "di" ) ) 5 ((0 : Int) :: ((-1) :: (1 :: ((@repeat_Z Int) ((0 : Int)) (2))))))
  ** (intArray2.full press 3 3 g)
  ** (intArray2.undef_full out 3 3)
|--
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> (((@Zlength Int) ((Znth i g __default))) = 3)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> forall (k : Int), ((((0 : Int) <= k) ∧ (k < 3)) -> (((0 : Int) <= (Znth k (Znth i g __default) (0 : Int))) ∧ ((Znth k (Znth i g __default) (0 : Int)) <= 100)))) ”
  &&  (intArray2.undef_full out 3 3)
  ** (intArray.full ( &( "dj" ) ) 5 (((@repeat_Z Int) ((0 : Int)) (3)) ++ ((-1) :: (1 :: (@List.nil Int)))))
  ** (intArray.full ( &( "di" ) ) 5 ((0 : Int) :: ((-1) :: (1 :: ((@repeat_Z Int) ((0 : Int)) (2))))))
  ** (intArray2.full press 3 3 g)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (d < 5)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < 3)) (PreH9 : ((0 : Int) <= d)) (PreH10 : (d <= 5)) (PreH11 : ((0 : Int) <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (d < 5) ” &&
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 3) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d <= 5) ” &&
  “ ((0 : Int) <= tog) ” &&
  “ (tog <= 500) ” &&
  “ (TogglePrefix g i j d tog) ”
  &&  (((( &( "dj" ) ) + (d * sizeof(INT)))) # Int |-> ((Znth d lights_dj (0 : Int))))
  ** (intArray.missing_i ( &( "dj" ) ) d (0 : Int) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (d < 5)) (PreH2 : (((@Zlength (List Int)) (g)) = 3)) (PreH3 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH4 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < 3)) (PreH9 : ((0 : Int) <= d)) (PreH10 : (d <= 5)) (PreH11 : ((0 : Int) <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ (d < 5) ” &&
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 3) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d <= 5) ” &&
  “ ((0 : Int) <= tog) ” &&
  “ (tog <= 500) ” &&
  “ (TogglePrefix g i j d tog) ”
  &&  (((( &( "di" ) ) + (d * sizeof(INT)))) # Int |-> ((Znth d lights_di (0 : Int))))
  ** (intArray.missing_i ( &( "di" ) ) d (0 : Int) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((j + (Znth d lights_dj (0 : Int))) < 3)) (PreH2 : ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int))) (PreH3 : ((i + (Znth d lights_di (0 : Int))) < 3)) (PreH4 : ((i + (Znth d lights_di (0 : Int))) >= (0 : Int))) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (List Int)) (g)) = 3)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH8 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < 3)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < 3)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 5)) (PreH15 : ((0 : Int) <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((j + (Znth d lights_dj (0 : Int))) < 3) ” &&
  “ ((j + (Znth d lights_dj (0 : Int))) >= (0 : Int)) ” &&
  “ ((i + (Znth d lights_di (0 : Int))) < 3) ” &&
  “ ((i + (Znth d lights_di (0 : Int))) >= (0 : Int)) ” &&
  “ (d < 5) ” &&
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 3) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d <= 5) ” &&
  “ ((0 : Int) <= tog) ” &&
  “ (tog <= 500) ” &&
  “ (TogglePrefix g i j d tog) ”
  &&  ((((press + ((i + (Znth d lights_di (0 : Int))) * (sizeof(INT) * 3))) + ((j + (Znth d lights_dj (0 : Int))) * sizeof(INT)))) # Int |-> (((@Znth Int) ((j + (Znth d lights_dj (0 : Int)))) ((Znth (i + (Znth d lights_di (0 : Int))) g __default)) ((0 : Int)))))
  ** (intArray.missing_i (press + ((i + (Znth d lights_di (0 : Int))) * (sizeof(INT) * 3))) (j + (Znth d lights_dj (0 : Int))) (0 : Int) 3 (Znth (i + (Znth d lights_di (0 : Int))) g __default))
  ** (intArray2.missing_i press (i + (Znth d lights_di (0 : Int))) (0 : Int) 3 3 g)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : ((Z.rem tog 2) ≠ (0 : Int))) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((Z.rem tog 2) ≠ (0 : Int)) ” &&
  “ (d >= 5) ” &&
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 3) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d <= 5) ” &&
  “ ((0 : Int) <= tog) ” &&
  “ (tog <= 500) ” &&
  “ (TogglePrefix g i j d tog) ”
  &&  ((((out + (i * (sizeof(INT) * 3))) + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i (out + (i * (sizeof(INT) * 3))) j (0 : Int) 3 (Znth i (staged_output (g) (((3 * i) + j))) __default_2))
  ** (intArray2.mixed_missing_i out i (0 : Int) 3 3 (staged_output (g) (((3 * i) + j))))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (press : Int) (out : Int) (i : Int) (j : Int) (d : Int) (tog : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (List (Option Int))),
forall (PreH1 : ((Z.rem tog 2) = (0 : Int))) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (List Int)) (g)) = 3)) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3))) (PreH5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < 3)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= 5)) (PreH12 : ((0 : Int) <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog)) ,
  (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)
  ** (intArray2.mixed_full out 3 3 (staged_output (g) (((3 * i) + j))))
|--
  “ ((Z.rem tog 2) = (0 : Int)) ” &&
  “ (d >= 5) ” &&
  “ (((@Zlength (List Int)) (g)) = 3) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < 3)) -> (((@Zlength Int) ((Znth r g __default))) = 3)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 3)) ∧ ((0 : Int) <= c)) ∧ (c < 3)) -> (((0 : Int) <= (Znth c (Znth r g __default) (0 : Int))) ∧ ((Znth c (Znth r g __default) (0 : Int)) <= 100))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 3) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d <= 5) ” &&
  “ ((0 : Int) <= tog) ” &&
  “ (tog <= 500) ” &&
  “ (TogglePrefix g i j d tog) ”
  &&  ((((out + (i * (sizeof(INT) * 3))) + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i (out + (i * (sizeof(INT) * 3))) j (0 : Int) 3 (Znth i (staged_output (g) (((3 * i) + j))) __default_2))
  ** (intArray2.mixed_missing_i out i (0 : Int) 3 3 (staged_output (g) (((3 * i) + j))))
  ** (intArray.full ( &( "di" ) ) 5 lights_di)
  ** (intArray.full ( &( "dj" ) ) 5 lights_dj)
  ** (intArray2.full press 3 3 g)

noncomputable def solver_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (out : Int) ,
  (intArray2.undef_full out 3 3)
|--
  (intArray2.mixed_full out 3 3 (staged_output (g) ((0 : Int))))
) ∨
(
forall (g : (List (List Int))) (out : Int) ,
  (intArray2.undef_full out 3 3)
|--
  (intArray2.mixed_full out 3 3 (staged_output (g) ((0 : Int))))
)

noncomputable def solver_which_implies_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (out : Int) ,
  (intArray2.undef_full out 3 3)
|--
  (intArray2.mixed_full out 3 3 (staged_output (g) ((0 : Int))))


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
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_4 : solver_entail_wit_4_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_5 : solver_entail_wit_4_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_goal
