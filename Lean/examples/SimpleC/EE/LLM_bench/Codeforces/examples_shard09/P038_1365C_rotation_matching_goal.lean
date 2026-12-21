import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P038_1365C_rotation_matching_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH10 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
  ** (ucharArray.undef_full cnt (sizeof(INT) * n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full cnt n ((@repeat_Z Int) ((0 : Int)) (n)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full pa (n + 1) pa_spec)
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full cnt n counts)
|--
  “ (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int)))) ”
) ∨
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full pa (n + 1) pa_spec)
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full cnt n counts)
|--
  “ (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int)))) ”
)

noncomputable def solver_safety_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full pa (n + 1) pa_spec)
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full cnt n counts)
|--
  “ (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full pa (n + 1) pa_spec)
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full cnt n counts)
|--
  “ ((INT_MIN) <= ((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int)))) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full pa (n + 1) pa_spec)
  ** ((( &( "shift" ) )) # Int |-> (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int)))))
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full cnt n counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) < (0 : Int))) (PreH2 : (v <= n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1))) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full pa (n + 1) pa_spec)
  ** ((( &( "shift" ) )) # Int |-> (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int)))))
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full cnt n counts)
|--
  “ ((((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full cnt n counts)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "shift" ) )) # Int |-> (shift))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  “ (((Znth shift counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth shift counts (0 : Int)) + 1)) ”
) ∨
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full cnt n counts)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "shift" ) )) # Int |-> (shift))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  “ (((Znth shift counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth shift counts (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full cnt n counts)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "shift" ) )) # Int |-> (shift))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  “ (((Znth shift counts (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full cnt n counts)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "shift" ) )) # Int |-> (shift))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  “ ((INT_MIN) <= ((Znth shift counts (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full cnt n counts)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "shift" ) )) # Int |-> (shift))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full cnt n ((@replace_Znth Int) (shift) (((Znth shift counts (0 : Int)) + 1)) (counts)))
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full cnt n ((@replace_Znth Int) (shift) (((Znth shift counts (0 : Int)) + 1)) (counts)))
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full cnt n counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  ((( &( "s" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full cnt n counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) > best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  (intArray.full cnt n counts)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "best" ) )) # Int |-> ((Znth s counts (0 : Int))))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  “ ((s + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) > best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  (intArray.full cnt n counts)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "best" ) )) # Int |-> ((Znth s counts (0 : Int))))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) <= best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  (intArray.full cnt n counts)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  “ ((s + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) <= best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  (intArray.full cnt n counts)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH9 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
  ** (intArray.undef_full cnt n)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n))) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (aligned_4 cnt) ” &&
  “ (((@Zlength Int) (pa_spec_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pb_spec_2)) = (n + 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec_2 (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec_2 (0 : Int)) = i))) ”
  &&  (intArray.full pa (n + 1) pa_spec_2)
  ** (intArray.full pb (n + 1) pb_spec_2)
  ** (ucharArray.undef_full cnt (sizeof(INT) * n))
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH9 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  (intArray.undef_full cnt n)
|--
  “ (aligned_4 cnt) ”
  &&  (ucharArray.undef_full cnt (sizeof(INT) * n))
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH9 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  (intArray.undef_full cnt n)
|--
  “ (aligned_4 cnt) ”

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH9 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  (intArray.undef_full cnt n)
|--
  (ucharArray.undef_full cnt (sizeof(INT) * n))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH10 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  (ucharArray.full cnt (sizeof(INT) * n) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT) * n))))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n))) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (aligned_4 cnt) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ”
  &&  (intArray.full pa (n + 1) pa_spec_2)
  ** (intArray.full pb (n + 1) pb_spec_2)
  ** (intArray.full cnt n ((@repeat_Z Int) ((0 : Int)) (n)))
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH10 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  (ucharArray.full cnt (sizeof(INT) * n) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT) * n))))
|--
  “ (PositionTable b pb_spec n) ” &&
  “ (PositionTable a pa_spec n) ”
  &&  (intArray.full cnt n ((@repeat_Z Int) ((0 : Int)) (n)))
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH10 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  (ucharArray.full cnt (sizeof(INT) * n) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT) * n))))
|--
  “ (PositionTable b pb_spec n) ”

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH10 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  (ucharArray.full cnt (sizeof(INT) * n) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT) * n))))
|--
  “ (PositionTable a pa_spec n) ”

noncomputable def solver_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH10 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  (ucharArray.full cnt (sizeof(INT) * n) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT) * n))))
|--
  (intArray.full cnt n ((@repeat_Z Int) ((0 : Int)) (n)))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) ,
  (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full cnt n ((@repeat_Z Int) ((0 : Int)) (n)))
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int), EX counts : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ” &&
  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n 1 counts) ”
  &&  (intArray.full pa (n + 1) pa_spec_2)
  ** (intArray.full pb (n + 1) pb_spec_2)
  ** (intArray.full cnt n counts)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) ,
  TT && emp 
|--
  “ (RotationTallyPrefix pa_spec pb_spec n 1 ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) ,
  (RotationTallyPrefix pa_spec pb_spec n 1 ((@repeat_Z Int) ((0 : Int)) (n)))

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) < (0 : Int))) (PreH2 : (v <= n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1))) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full cnt n counts)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ ((0 : Int) <= (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n)) ” &&
  “ ((((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) < n) ” &&
  “ ((((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) = (Z.rem (((Znth v pa_spec_2 (0 : Int)) - (Znth v pb_spec_2 (0 : Int))) + n) n)) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ” &&
  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n v counts_2) ”
  &&  (intArray.full pa (n + 1) pa_spec_2)
  ** (intArray.full pb (n + 1) pb_spec_2)
  ** (intArray.full cnt n counts_2)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) < (0 : Int))) (PreH2 : (v <= n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1))) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  TT && emp 
|--
  “ ((((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n)) ” &&
  “ ((0 : Int) <= (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) < (0 : Int))) (PreH2 : (v <= n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1))) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  ((((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))

noncomputable def solver_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) < (0 : Int))) (PreH2 : (v <= n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1))) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  ((0 : Int) <= (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n))

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) >= (0 : Int))) (PreH2 : (v <= n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1))) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full cnt n counts)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ ((0 : Int) <= ((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int)))) ” &&
  “ (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) < n) ” &&
  “ (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) = (Z.rem (((Znth v pa_spec_2 (0 : Int)) - (Znth v pb_spec_2 (0 : Int))) + n) n)) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ” &&
  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n v counts_2) ”
  &&  (intArray.full pa (n + 1) pa_spec_2)
  ** (intArray.full pb (n + 1) pb_spec_2)
  ** (intArray.full cnt n counts_2)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) >= (0 : Int))) (PreH2 : (v <= n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1))) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  TT && emp 
|--
  “ (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n)) ” &&
  “ (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) < n) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) >= (0 : Int))) (PreH2 : (v <= n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1))) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))

noncomputable def solver_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) >= (0 : Int))) (PreH2 : (v <= n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1))) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) < n)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full cnt n ((@replace_Znth Int) (shift) (((Znth shift counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (1 <= (v + 1)) ” &&
  “ ((v + 1) <= (n + 1)) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ” &&
  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n (v + 1) counts_2) ”
  &&  (intArray.full pa (n + 1) pa_spec_2)
  ** (intArray.full pb (n + 1) pb_spec_2)
  ** (intArray.full cnt n counts_2)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  TT && emp 
|--
  “ (RotationTallyPrefix pa_spec pb_spec n (v + 1) ((@replace_Znth Int) (shift) (((Znth shift counts (0 : Int)) + 1)) (counts))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (RotationTallyPrefix pa_spec pb_spec n (v + 1) ((@replace_Znth Int) (shift) (((Znth shift counts (0 : Int)) + 1)) (counts)))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full cnt n counts)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ” &&
  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n (n + 1) counts_2) ” &&
  “ (CountPrefixMaximum counts_2 (0 : Int) (0 : Int)) ”
  &&  (intArray.full pa (n + 1) pa_spec_2)
  ** (intArray.full pb (n + 1) pb_spec_2)
  ** (intArray.full cnt n counts_2)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  TT && emp 
|--
  “ (CountPrefixMaximum counts (0 : Int) (0 : Int)) ” &&
  “ (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (CountPrefixMaximum counts (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)

noncomputable def solver_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) > best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  (intArray.full cnt n counts)
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ ((0 : Int) <= (s + 1)) ” &&
  “ ((s + 1) <= n) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ” &&
  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n (n + 1) counts_2) ” &&
  “ (CountPrefixMaximum counts_2 (s + 1) (Znth s counts (0 : Int))) ”
  &&  (intArray.full pa (n + 1) pa_spec_2)
  ** (intArray.full pb (n + 1) pb_spec_2)
  ** (intArray.full cnt n counts_2)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) > best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  TT && emp 
|--
  “ (CountPrefixMaximum counts (s + 1) (Znth s counts (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) > best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  (CountPrefixMaximum counts (s + 1) (Znth s counts (0 : Int)))

noncomputable def solver_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) <= best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  (intArray.full cnt n counts)
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ ((0 : Int) <= (s + 1)) ” &&
  “ ((s + 1) <= n) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ” &&
  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n (n + 1) counts_2) ” &&
  “ (CountPrefixMaximum counts_2 (s + 1) best) ”
  &&  (intArray.full pa (n + 1) pa_spec_2)
  ** (intArray.full pb (n + 1) pb_spec_2)
  ** (intArray.full cnt n counts_2)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) <= best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  TT && emp 
|--
  “ (CountPrefixMaximum counts (s + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) <= best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  (CountPrefixMaximum counts (s + 1) best)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : (s >= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : ((0 : Int) <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH12 : (CountPrefixMaximum counts s best)) ,
  (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full cnt n counts)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_lib.Spec  a b best) ” &&
  “ (((@Zlength Int) (pa_spec_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pb_spec_2)) = (n + 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec_2 (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec_2 (0 : Int)) = i))) ”
  &&  (intArray.full pa (n + 1) pa_spec_2)
  ** (intArray.full pb (n + 1) pb_spec_2)
  ** (intArray.full_shape cnt n)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : (s >= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : ((0 : Int) <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH12 : (CountPrefixMaximum counts s best)) ,
  (intArray.full cnt n counts)
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i))) ” &&
  “ (((@Zlength Int) (pb_spec)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pa_spec)) = (n + 1)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_lib.Spec  a b best) ”
  &&  (intArray.full_shape cnt n)
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : (s >= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : ((0 : Int) <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH12 : (CountPrefixMaximum counts s best)) ,
  (intArray.full cnt n counts)
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i))) ”

noncomputable def solver_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : (s >= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : ((0 : Int) <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH12 : (CountPrefixMaximum counts s best)) ,
  (intArray.full cnt n counts)
|--
  “ (((@Zlength Int) (pb_spec)) = (n + 1)) ”

noncomputable def solver_return_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : (s >= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : ((0 : Int) <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH12 : (CountPrefixMaximum counts s best)) ,
  (intArray.full cnt n counts)
|--
  “ (((@Zlength Int) (pa_spec)) = (n + 1)) ”

noncomputable def solver_return_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : (s >= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : ((0 : Int) <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH12 : (CountPrefixMaximum counts s best)) ,
  (intArray.full cnt n counts)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_lib.Spec  a b best) ”

noncomputable def solver_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : (s >= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : ((0 : Int) <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH12 : (CountPrefixMaximum counts s best)) ,
  (intArray.full cnt n counts)
|--
  (intArray.full_shape cnt n)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH10 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
  ** (ucharArray.undef_full cnt (sizeof(INT) * n))
|--
  “ ((0 : Int) <= (sizeof(INT) * n)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n))) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (aligned_4 cnt) ” &&
  “ (((@Zlength Int) (pa_spec)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pb_spec)) = (n + 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i))) ”
  &&  (ucharArray.undef_full cnt (sizeof(INT) * n))
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full cnt n counts)
|--
  “ (v <= n) ” &&
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (1 <= v) ” &&
  “ (v <= (n + 1)) ” &&
  “ (PositionTable a pa_spec n) ” &&
  “ (PositionTable b pb_spec n) ” &&
  “ (RotationTallyPrefix pa_spec pb_spec n v counts) ”
  &&  (((pa + (v * sizeof(INT)))) # Int |-> ((Znth v pa_spec (0 : Int))))
  ** (intArray.missing_i pa v (0 : Int) (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full cnt n counts)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full cnt n counts)
|--
  “ (v <= n) ” &&
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (1 <= v) ” &&
  “ (v <= (n + 1)) ” &&
  “ (PositionTable a pa_spec n) ” &&
  “ (PositionTable b pb_spec n) ” &&
  “ (RotationTallyPrefix pa_spec pb_spec n v counts) ”
  &&  (((pb + (v * sizeof(INT)))) # Int |-> ((Znth v pb_spec (0 : Int))))
  ** (intArray.missing_i pb v (0 : Int) (n + 1) pb_spec)
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full cnt n counts)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full cnt n counts)
|--
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ ((0 : Int) <= shift) ” &&
  “ (shift < n) ” &&
  “ (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n)) ” &&
  “ (PositionTable a pa_spec n) ” &&
  “ (PositionTable b pb_spec n) ” &&
  “ (RotationTallyPrefix pa_spec pb_spec n v counts) ”
  &&  (((cnt + (shift * sizeof(INT)))) # Int |-> ((Znth shift counts (0 : Int))))
  ** (intArray.missing_i cnt shift (0 : Int) n counts)
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (intArray.full cnt n counts)
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ ((0 : Int) <= shift) ” &&
  “ (shift < n) ” &&
  “ (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n)) ” &&
  “ (PositionTable a pa_spec n) ” &&
  “ (PositionTable b pb_spec n) ” &&
  “ (RotationTallyPrefix pa_spec pb_spec n v counts) ”
  &&  (((cnt + (shift * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i cnt shift (0 : Int) n counts)
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : (s < n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : ((0 : Int) <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH12 : (CountPrefixMaximum counts s best)) ,
  (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
  ** (intArray.full cnt n counts)
|--
  “ (s < n) ” &&
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= n) ” &&
  “ (PositionTable a pa_spec n) ” &&
  “ (PositionTable b pb_spec n) ” &&
  “ (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts) ” &&
  “ (CountPrefixMaximum counts s best) ”
  &&  (((cnt + (s * sizeof(INT)))) # Int |-> ((Znth s counts (0 : Int))))
  ** (intArray.missing_i cnt s (0 : Int) n counts)
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) > best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  (intArray.full cnt n counts)
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)
|--
  “ ((Znth s counts (0 : Int)) > best) ” &&
  “ (s < n) ” &&
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= n) ” &&
  “ (PositionTable a pa_spec n) ” &&
  “ (PositionTable b pb_spec n) ” &&
  “ (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts) ” &&
  “ (CountPrefixMaximum counts s best) ”
  &&  (((cnt + (s * sizeof(INT)))) # Int |-> ((Znth s counts (0 : Int))))
  ** (intArray.missing_i cnt s (0 : Int) n counts)
  ** (intArray.full pa (n + 1) pa_spec)
  ** (intArray.full pb (n + 1) pb_spec)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal
