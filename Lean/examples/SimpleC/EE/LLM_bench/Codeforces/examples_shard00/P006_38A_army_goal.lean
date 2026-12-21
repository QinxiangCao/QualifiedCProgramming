import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P006_38A_army_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (years : (List Int)) (d : Int) (a : Int) (b : Int) ,
forall (PreH1 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH2 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH3 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH4 : (1 <= a)) (PreH5 : (a < b)) (PreH6 : (b <= (((@Zlength Int) (years)) + 1))) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** (intArray.full d (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (years : (List Int)) (d : Int) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  (intArray.full d (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> ((ans + (Znth i ((0 : Int) :: years) (0 : Int)))))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (years : (List Int)) (d : Int) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  (intArray.full d (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> ((ans + (Znth i ((0 : Int) :: years) (0 : Int)))))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (years : (List Int)) (d : Int) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  (intArray.full d (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)
|--
  “ ((ans + (Znth i ((0 : Int) :: years) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ans + (Znth i ((0 : Int) :: years) (0 : Int)))) ”
) ∨
(
forall (years : (List Int)) (d : Int) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  (intArray.full d (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)
|--
  “ ((ans + (Znth i ((0 : Int) :: years) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ans + (Znth i ((0 : Int) :: years) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (years : (List Int)) (d : Int) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  (intArray.full d (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)
|--
  “ ((ans + (Znth i ((0 : Int) :: years) (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (years : (List Int)) (d : Int) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  (intArray.full d (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)
|--
  “ ((INT_MIN) <= (ans + (Znth i ((0 : Int) :: years) (0 : Int)))) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (years : (List Int)) (d : Int) (a : Int) (b : Int) ,
forall (PreH1 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH2 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH3 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH4 : (1 <= a)) (PreH5 : (a < b)) (PreH6 : (b <= (((@Zlength Int) (years)) + 1))) ,
  (intArray.full d (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)
|--
  “ (2 <= (((@Zlength Int) (years)) + 1)) ” &&
  “ ((((@Zlength Int) (years)) + 1) <= 100) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100))) ” &&
  “ (1 <= a) ” &&
  “ (a <= a) ” &&
  “ (a <= b) ” &&
  “ (b <= (((@Zlength Int) (years)) + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (100 * (a - a))) ” &&
  “ (Spec (((@Zlength Int) (years)) + 1) years a a (0 : Int)) ”
  &&  (intArray.full d (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)
) ∨
(
forall (years : (List Int)) (a : Int) (b : Int) ,
forall (PreH1 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH2 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH3 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH4 : (1 <= a)) (PreH5 : (a < b)) (PreH6 : (b <= (((@Zlength Int) (years)) + 1))) ,
  TT && emp 
|--
  “ (Spec (((@Zlength Int) (years)) + 1) years a a (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (years : (List Int)) (a : Int) (b : Int) ,
forall (PreH1 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH2 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH3 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH4 : (1 <= a)) (PreH5 : (a < b)) (PreH6 : (b <= (((@Zlength Int) (years)) + 1))) ,
  (Spec (((@Zlength Int) (years)) + 1) years a a (0 : Int))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (years : (List Int)) (d : Int) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  (intArray.full d (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)
|--
  “ (2 <= (((@Zlength Int) (years)) + 1)) ” &&
  “ ((((@Zlength Int) (years)) + 1) <= 100) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100))) ” &&
  “ (1 <= a) ” &&
  “ (a <= (i + 1)) ” &&
  “ ((i + 1) <= b) ” &&
  “ (b <= (((@Zlength Int) (years)) + 1)) ” &&
  “ ((0 : Int) <= (ans + (Znth i ((0 : Int) :: years) (0 : Int)))) ” &&
  “ ((ans + (Znth i ((0 : Int) :: years) (0 : Int))) <= (100 * ((i + 1) - a))) ” &&
  “ (Spec (((@Zlength Int) (years)) + 1) years a (i + 1) (ans + (Znth i ((0 : Int) :: years) (0 : Int)))) ”
  &&  (intArray.full d (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)
) ∨
(
forall (years : (List Int)) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  TT && emp 
|--
  “ (Spec (((@Zlength Int) (years)) + 1) years a (i + 1) (ans + (Znth i ((0 : Int) :: years) (0 : Int)))) ” &&
  “ ((ans + (Znth i ((0 : Int) :: years) (0 : Int))) <= (100 * ((i + 1) - a))) ” &&
  “ ((0 : Int) <= (ans + (Znth i ((0 : Int) :: years) (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (years : (List Int)) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  (Spec (((@Zlength Int) (years)) + 1) years a (i + 1) (ans + (Znth i ((0 : Int) :: years) (0 : Int))))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (years : (List Int)) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  ((ans + (Znth i ((0 : Int) :: years) (0 : Int))) <= (100 * ((i + 1) - a)))

noncomputable def solver_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (years : (List Int)) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  ((0 : Int) <= (ans + (Znth i ((0 : Int) :: years) (0 : Int))))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (years : (List Int)) (d : Int) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  (intArray.full d (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)
|--
  “ (Spec (((@Zlength Int) (years)) + 1) years a b ans) ”
  &&  (intArray.full d (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)
) ∨
(
forall (years : (List Int)) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  TT && emp 
|--
  “ (Spec (((@Zlength Int) (years)) + 1) years a b ans) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (years : (List Int)) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  (Spec (((@Zlength Int) (years)) + 1) years a b ans)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (years : (List Int)) (d : Int) (a : Int) (b : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Int) (years)) + 1))) (PreH3 : ((((@Zlength Int) (years)) + 1) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Int) (years)) + 1))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= (100 * (i - a)))) (PreH11 : (Spec (((@Zlength Int) (years)) + 1) years a i ans)) ,
  (intArray.full d (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)
|--
  “ (i < b) ” &&
  “ (2 <= (((@Zlength Int) (years)) + 1)) ” &&
  “ ((((@Zlength Int) (years)) + 1) <= 100) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (years)))) -> ((1 <= (Znth idx years (0 : Int))) ∧ ((Znth idx years (0 : Int)) <= 100))) ” &&
  “ (1 <= a) ” &&
  “ (a <= i) ” &&
  “ (i <= b) ” &&
  “ (b <= (((@Zlength Int) (years)) + 1)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= (100 * (i - a))) ” &&
  “ (Spec (((@Zlength Int) (years)) + 1) years a i ans) ”
  &&  (((d + (i * sizeof(INT)))) # Int |-> ((Znth i ((0 : Int) :: years) (0 : Int))))
  ** (intArray.missing_i d i (0 : Int) (((@Zlength Int) (years)) + 1) ((0 : Int) :: years))
  ** (intArray.undef_seg d (((@Zlength Int) (years)) + 1) 101)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_goal
