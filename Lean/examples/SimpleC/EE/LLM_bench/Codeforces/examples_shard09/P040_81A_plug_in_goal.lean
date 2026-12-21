import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P040_81A_plug_in_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((( &( "top" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.full s n text)
  ** (charArray.undef_full out (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "top" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.full s n text)
  ** (charArray.undef_full out (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (stack)))) (PreH11 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (charArray.full s n text)
  ** (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (top > (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Int) (stack)))) (PreH12 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (charArray.full s n text)
  ** (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))
|--
  “ ((top - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (top - 1)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (top > (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Int) (stack)))) (PreH12 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (charArray.full s n text)
  ** (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) = (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full s n text)
  ** (charArray.full out top stack)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (charArray.undef_seg out top (n + 1))
|--
  “ ((top - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (top - 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) = (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full s n text)
  ** (charArray.full out top stack)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (charArray.undef_seg out top (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (top <= (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Int) (stack)))) (PreH12 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full out (top + 1) (stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (top + 1) (n + 1))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
|--
  “ ((top + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (top + 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (top <= (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Int) (stack)))) (PreH12 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full out (top + 1) (stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (top + 1) (n + 1))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) ≠ (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full out (top + 1) (stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (top + 1) (n + 1))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
|--
  “ ((top + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (top + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) ≠ (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full out (top + 1) (stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (top + 1) (n + 1))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) = (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full s n text)
  ** (charArray.full out top stack)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> ((top - 1)))
  ** (charArray.undef_seg out top (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) = (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full s n text)
  ** (charArray.full out top stack)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> ((top - 1)))
  ** (charArray.undef_seg out top (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (top <= (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Int) (stack)))) (PreH12 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full out (top + 1) (stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (top + 1) (n + 1))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> ((top + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (top <= (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Int) (stack)))) (PreH12 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full out (top + 1) (stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (top + 1) (n + 1))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> ((top + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) ≠ (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full out (top + 1) (stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (top + 1) (n + 1))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> ((top + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) ≠ (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full out (top + 1) (stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (top + 1) (n + 1))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> ((top + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (stack)))) (PreH11 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (charArray.full s n text)
  ** (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  (charArray.full s n text)
  ** (charArray.undef_full out (n + 1))
|--
  EX stack : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = ((@Zlength Int) (stack))) ” &&
  “ (Spec ((@sublist Int) ((0 : Int)) ((0 : Int)) (text)) stack) ”
  &&  (charArray.full s n text)
  ** (charArray.full out (0 : Int) stack)
  ** (charArray.undef_seg out (0 : Int) (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  TT && emp 
|--
  “ (Spec ((@sublist Int) ((0 : Int)) ((0 : Int)) (text)) (@List.nil Int)) ” &&
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  (Spec ((@sublist Int) ((0 : Int)) ((0 : Int)) (text)) (@List.nil Int))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((0 : Int) = ((@Zlength Int) ((@List.nil Int))))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) = (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full s n text)
  ** (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))
|--
  EX stack_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (top - 1)) ” &&
  “ ((top - 1) <= (i + 1)) ” &&
  “ ((top - 1) = ((@Zlength Int) (stack_2))) ” &&
  “ (Spec ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) stack_2) ”
  &&  (charArray.full s n text)
  ** (charArray.full out (top - 1) stack_2)
  ** (charArray.undef_seg out (top - 1) (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) = (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))
|--
  EX stack_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (top - 1)) ” &&
  “ ((top - 1) <= (i + 1)) ” &&
  “ ((top - 1) = ((@Zlength Int) (stack_2))) ” &&
  “ (Spec ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) stack_2) ”
  &&  (charArray.full out (top - 1) stack_2)
  ** (charArray.undef_seg out (top - 1) (n + 1))
)

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (top <= (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Int) (stack)))) (PreH12 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full out (top + 1) (stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (top + 1) (n + 1))
  ** (charArray.full s n text)
|--
  EX stack_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (top + 1)) ” &&
  “ ((top + 1) <= (i + 1)) ” &&
  “ ((top + 1) = ((@Zlength Int) (stack_2))) ” &&
  “ (Spec ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) stack_2) ”
  &&  (charArray.full s n text)
  ** (charArray.full out (top + 1) stack_2)
  ** (charArray.undef_seg out (top + 1) (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (top <= (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Int) (stack)))) (PreH12 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  TT && emp 
|--
  “ (Spec ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) (stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int)))) ” &&
  “ ((top + 1) = ((@Zlength Int) ((stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (top <= (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Int) (stack)))) (PreH12 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (Spec ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) (stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int))))

noncomputable def solver_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (top <= (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Int) (stack)))) (PreH12 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  ((top + 1) = ((@Zlength Int) ((stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int))))))

noncomputable def solver_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) ≠ (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full out (top + 1) (stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (top + 1) (n + 1))
  ** (charArray.full s n text)
|--
  EX stack_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (top + 1)) ” &&
  “ ((top + 1) <= (i + 1)) ” &&
  “ ((top + 1) = ((@Zlength Int) (stack_2))) ” &&
  “ (Spec ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) stack_2) ”
  &&  (charArray.full s n text)
  ** (charArray.full out (top + 1) stack_2)
  ** (charArray.undef_seg out (top + 1) (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) ≠ (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  TT && emp 
|--
  “ (Spec ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) (stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int)))) ” &&
  “ ((top + 1) = ((@Zlength Int) ((stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) ≠ (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (Spec ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) (stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int))))

noncomputable def solver_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) ≠ (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  ((top + 1) = ((@Zlength Int) ((stack ++ ((Znth i text (0 : Int)) :: (@List.nil Int))))))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (stack)))) (PreH11 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full out (top + 1) (stack ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (top + 1) (n + 1))
  ** (charArray.full s n text)
|--
  EX out_spec : (List Int),
  “ (Spec text out_spec) ” &&
  “ (top = ((@Zlength Int) (out_spec))) ”
  &&  (charArray.full s n text)
  ** (charArray.full out (((@Zlength Int) (out_spec)) + 1) (out_spec ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (out_spec)) + 1) (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (stack)))) (PreH11 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full out (top + 1) (stack ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (top + 1) (n + 1))
|--
  EX out_spec : (List Int),
  “ (Spec text out_spec) ” &&
  “ (top = ((@Zlength Int) (out_spec))) ”
  &&  (charArray.full out (((@Zlength Int) (out_spec)) + 1) (out_spec ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (out_spec)) + 1) (n + 1))
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (top > (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Int) (stack)))) (PreH12 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full s n text)
  ** (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))
|--
  “ (top > (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= i) ” &&
  “ (top = ((@Zlength Int) (stack))) ” &&
  “ (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack) ”
  &&  (((out + ((top - 1) * sizeof(CHAR)))) # Char |-> ((Znth (top - 1) stack (0 : Int))))
  ** (charArray.missing_i out (top - 1) (0 : Int) top stack)
  ** (charArray.full s n text)
  ** (charArray.undef_seg out top (n + 1))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (top > (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Int) (stack)))) (PreH12 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full out top stack)
  ** (charArray.full s n text)
  ** (charArray.undef_seg out top (n + 1))
|--
  “ (top > (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= i) ” &&
  “ (top = ((@Zlength Int) (stack))) ” &&
  “ (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i text (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) n text)
  ** (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (top <= (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Int) (stack)))) (PreH12 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full s n text)
  ** (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))
|--
  “ (top <= (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= i) ” &&
  “ (top = ((@Zlength Int) (stack))) ” &&
  “ (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i text (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) n text)
  ** (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (top <= (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Int) (stack)))) (PreH12 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full s n text)
  ** (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))
|--
  “ (top <= (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= i) ” &&
  “ (top = ((@Zlength Int) (stack))) ” &&
  “ (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack) ”
  &&  (((out + (top * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (top + 1) (n + 1))
  ** (charArray.full s n text)
  ** (charArray.full out top stack)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) ≠ (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full s n text)
  ** (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))
|--
  “ ((Znth (top - 1) stack (0 : Int)) ≠ (Znth i text (0 : Int))) ” &&
  “ (top > (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= i) ” &&
  “ (top = ((@Zlength Int) (stack))) ” &&
  “ (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i text (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) n text)
  ** (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : ((Znth (top - 1) stack (0 : Int)) ≠ (Znth i text (0 : Int)))) (PreH2 : (top > (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Int) (stack)))) (PreH13 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full s n text)
  ** (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))
|--
  “ ((Znth (top - 1) stack (0 : Int)) ≠ (Znth i text (0 : Int))) ” &&
  “ (top > (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= i) ” &&
  “ (top = ((@Zlength Int) (stack))) ” &&
  “ (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack) ”
  &&  (((out + (top * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (top + 1) (n + 1))
  ** (charArray.full s n text)
  ** (charArray.full out top stack)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (out : Int) (stack : (List Int)) (i : Int) (top : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (stack)))) (PreH11 : (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack)) ,
  (charArray.full s n text)
  ** (charArray.full out top stack)
  ** (charArray.undef_seg out top (n + 1))
|--
  “ (i >= n) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= i) ” &&
  “ (top = ((@Zlength Int) (stack))) ” &&
  “ (Spec ((@sublist Int) ((0 : Int)) (i) (text)) stack) ”
  &&  (((out + (top * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (top + 1) (n + 1))
  ** (charArray.full s n text)
  ** (charArray.full out top stack)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_goal
