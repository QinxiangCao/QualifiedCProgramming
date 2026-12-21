import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P008_1537B_bad_boy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "j" ) )) # Int64 |-> (j))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "j" ) )) # Int64 |-> (j))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 4)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** (int64Array.undef_seg out 1 4)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "j" ) )) # Int64 |-> (j))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** (int64Array.undef_seg out 1 4)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "j" ) )) # Int64 |-> (j))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (int64Array.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "j" ) )) # Int64 |-> (j))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (int64Array.undef_seg out ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT64)))) # Int64 |-> (n))
  ** (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "j" ) )) # Int64 |-> (j))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (int64Array.undef_seg out (((1 + 1) + 1) + 1) 4)
  ** (((out + (3 * sizeof(INT64)))) # Int64 |-> (m))
  ** (((out + (2 * sizeof(INT64)))) # Int64 |-> (n))
  ** (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
|--
  EX p : (Int × Int), EX q : (Int × Int),
  “ (Spec n m start p q) ”
  &&  (int64Array.full out 4 ((zpair_fst (p)) :: ((zpair_snd (p)) :: ((zpair_fst (q)) :: ((zpair_snd (q)) :: (@List.nil Int))))))
) ∨
(
forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= 9223372036854775807)) (PreH2 : (n <= 9223372036854775807)) (PreH3 : (m <= 9223372036854775807)) (PreH4 : (1 >= (-9223372036854775808))) (PreH5 : (n >= (-9223372036854775808))) (PreH6 : (m >= (-9223372036854775808))) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000000)) (PreH11 : (i = (zpair_fst (start)))) (PreH12 : (j = (zpair_snd (start)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= j)) (PreH16 : (j <= m)) ,
  (((out + (3 * sizeof(INT64)))) # Int64 |-> (m))
  ** (((out + (2 * sizeof(INT64)))) # Int64 |-> (n))
  ** (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
|--
  EX p : (Int × Int), EX q : (Int × Int),
  “ (Spec n m start p q) ”
  &&  (int64Array.full out 4 ((zpair_fst (p)) :: ((zpair_snd (p)) :: ((zpair_fst (q)) :: ((zpair_snd (q)) :: (@List.nil Int))))))
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (int64Array.undef_full out 4)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (i = (zpair_fst (start))) ” &&
  “ (j = (zpair_snd (start))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= m) ”
  &&  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg out 1 4)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** (int64Array.undef_seg out 1 4)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (i = (zpair_fst (start))) ” &&
  “ (j = (zpair_snd (start))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= m) ”
  &&  (((out + (1 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (int64Array.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (i = (zpair_fst (start))) ” &&
  “ (j = (zpair_snd (start))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= m) ”
  &&  (((out + (2 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_missing_i out 2 (1 + 1) 4)
  ** (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (int64Array.undef_seg out ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT64)))) # Int64 |-> (n))
  ** (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (i = (zpair_fst (start))) ” &&
  “ (j = (zpair_snd (start))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= m) ”
  &&  (((out + (3 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_missing_i out 3 ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT64)))) # Int64 |-> (n))
  ** (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_goal
