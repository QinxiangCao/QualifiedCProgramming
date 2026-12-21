import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P034_1999E_triple_operations_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) ,
forall (PreH1 : (1 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (((@Zlength Int) (ls)) = q)) (PreH4 : (((@Zlength Int) (rs)) = q)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((1 <= (Znth i ls (0 : Int))) ∧ ((Znth i ls (0 : Int)) < (Znth i rs (0 : Int)))) ∧ ((Znth i rs (0 : Int)) <= 200000)))) ,
  ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.undef_full ( &( "fv" ) ) 200005)
  ** (int64Array.undef_full ( &( "pre" ) ) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) ,
forall (PreH1 : (1 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (((@Zlength Int) (ls)) = q)) (PreH4 : (((@Zlength Int) (rs)) = q)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((1 <= (Znth i ls (0 : Int))) ∧ ((Znth i ls (0 : Int)) < (Znth i rs (0 : Int)))) ∧ ((Znth i rs (0 : Int)) <= 200000)))) ,
  ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.undef_full ( &( "fv" ) ) 200005)
  ** (int64Array.undef_full ( &( "pre" ) ) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) ,
forall (PreH1 : (1 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (((@Zlength Int) (ls)) = q)) (PreH4 : (((@Zlength Int) (rs)) = q)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((1 <= (Znth i ls (0 : Int))) ∧ ((Znth i ls (0 : Int)) < (Znth i rs (0 : Int)))) ∧ ((Znth i rs (0 : Int)) <= 200000)))) ,
  (((( &( "fv" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "fv" ) ) 1 200005)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.undef_full ( &( "pre" ) ) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) ,
forall (PreH1 : (1 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (((@Zlength Int) (ls)) = q)) (PreH4 : (((@Zlength Int) (rs)) = q)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((1 <= (Znth i ls (0 : Int))) ∧ ((Znth i ls (0 : Int)) < (Znth i rs (0 : Int)))) ∧ ((Znth i rs (0 : Int)) <= 200000)))) ,
  (((( &( "fv" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "fv" ) ) 1 200005)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.undef_full ( &( "pre" ) ) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) ,
forall (PreH1 : (1 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (((@Zlength Int) (ls)) = q)) (PreH4 : (((@Zlength Int) (rs)) = q)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((1 <= (Znth i ls (0 : Int))) ∧ ((Znth i ls (0 : Int)) < (Znth i rs (0 : Int)))) ∧ ((Znth i rs (0 : Int)) <= 200000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (((( &( "pre" ) ) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.undef_seg ( &( "pre" ) ) 1 200005)
  ** (((( &( "fv" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "fv" ) ) 1 200005)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (((@Zlength Int) (ls)) = q)) (PreH4 : (((@Zlength Int) (rs)) = q)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= 200005)) (PreH8 : (TripleTablesPrefix fvs pres i)) ,
  ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ (200005 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 200005) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1)) ”
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ ((INT_MIN) <= ((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ ((i ≠ (INT_MIN)) ∨ (3 ≠ (-1))) ” &&
  “ (3 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ (((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int)))) ”
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ (((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ (((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int)))) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (int64Array.seg ( &( "pre" ) ) (0 : Int) (i + 1) (pres ++ (((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pre" ) ) (i + 1) 200005)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (int64Array.seg ( &( "pre" ) ) (0 : Int) (i + 1) (pres ++ (((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pre" ) ) (i + 1) 200005)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 200005)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= 200005)) (PreH9 : (TripleTablesPrefix fvs pres i)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (int64Array.seg out (0 : Int) (i + 1) (outs ++ (((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) q)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (int64Array.seg out (0 : Int) (i + 1) (outs ++ (((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) q)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
|--
  “ (((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int))))) ”
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
|--
  “ (((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int))))) ”
)

noncomputable def solver_safety_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
|--
  “ (((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_19_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
|--
  “ ((-9223372036854775808) <= ((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int))))) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
|--
  “ (((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) ”
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
|--
  “ (((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) ”
)

noncomputable def solver_safety_wit_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
|--
  “ (((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_20_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
|--
  “ ((-9223372036854775808) <= ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (intArray.full l q ls)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full r q rs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
|--
  “ ((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int)))) ”
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (intArray.full l q ls)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full r q rs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
|--
  “ ((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int)))) ”
)

noncomputable def solver_safety_wit_21_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (intArray.full l q ls)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full r q rs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
|--
  “ ((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_21_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (intArray.full l q ls)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full r q rs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
|--
  “ ((-9223372036854775808) <= (2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int)))) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
|--
  “ (2 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 2) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) ,
forall (PreH1 : (1 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (((@Zlength Int) (ls)) = q)) (PreH4 : (((@Zlength Int) (rs)) = q)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((1 <= (Znth i ls (0 : Int))) ∧ ((Znth i ls (0 : Int)) < (Znth i rs (0 : Int)))) ∧ ((Znth i rs (0 : Int)) <= 200000)))) ,
  (((( &( "pre" ) ) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.undef_seg ( &( "pre" ) ) 1 200005)
  ** (((( &( "fv" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "fv" ) ) 1 200005)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
|--
  EX fvs : (List Int), EX pres : (List Int),
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 200005) ” &&
  “ (TripleTablesPrefix fvs pres 1) ”
  &&  (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) 1 fvs)
  ** (intArray.undef_seg ( &( "fv" ) ) 1 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) 1 pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) 1 200005)
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) ,
forall (PreH1 : ((0 : Int) <= 9223372036854775807)) (PreH2 : ((0 : Int) >= (-9223372036854775808))) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (1 <= q)) (PreH6 : (q <= 10000)) (PreH7 : (((@Zlength Int) (ls)) = q)) (PreH8 : (((@Zlength Int) (rs)) = q)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((1 <= (Znth i ls (0 : Int))) ∧ ((Znth i ls (0 : Int)) < (Znth i rs (0 : Int)))) ∧ ((Znth i rs (0 : Int)) <= 200000)))) ,
  (((( &( "pre" ) ) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (((( &( "fv" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
|--
  EX fvs : (List Int), EX pres : (List Int),
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 200005) ” &&
  “ (TripleTablesPrefix fvs pres 1) ”
  &&  (intArray.seg ( &( "fv" ) ) (0 : Int) 1 fvs)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) 1 pres)
)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i < 200005)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= 200005)) (PreH9 : (TripleTablesPrefix fvs pres i)) ,
  ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ ((0 : Int) <= (Z.quot i 3)) ” &&
  “ ((Z.quot i 3) < i) ” &&
  “ (q <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (i < 200005) ” &&
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= 200005) ” &&
  “ (TripleTablesPrefix fvs pres i) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  TT && emp 
|--
  “ ((Z.quot i 3) < i) ” &&
  “ ((0 : Int) <= (Z.quot i 3)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  ((Z.quot i 3) < i)

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  ((0 : Int) <= (Z.quot i 3))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (int64Array.seg ( &( "pre" ) ) (0 : Int) (i + 1) (pres ++ (((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pre" ) ) (i + 1) 200005)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
|--
  EX fvs_2 : (List Int), EX pres_2 : (List Int),
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= 200005) ” &&
  “ (TripleTablesPrefix fvs_2 pres_2 (i + 1)) ”
  &&  (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) fvs_2)
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) (i + 1) pres_2)
  ** (int64Array.undef_seg ( &( "pre" ) ) (i + 1) 200005)
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  TT && emp 
|--
  “ (TripleTablesPrefix (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (pres ++ (((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) :: (@List.nil Int))) (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (TripleTablesPrefix (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (pres ++ (((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) :: (@List.nil Int))) (i + 1))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 200005)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= 200005)) (PreH9 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  EX fvs_2 : (List Int), EX pres_2 : (List Int), EX outs : (List Int),
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (TripleTablesPrefix fvs_2 pres_2 200005) ” &&
  “ (TripleTablesBridge fvs_2 pres_2) ” &&
  “ (TripleClosedFormBridge fvs_2 pres_2) ” &&
  “ (TripleOutputsPrefix ls rs outs (0 : Int)) ”
  &&  (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.seg out (0 : Int) (0 : Int) outs)
  ** (int64Array.undef_seg out (0 : Int) q)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs_2)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres_2)
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 200005)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= 200005)) (PreH9 : (TripleTablesPrefix fvs pres i)) ,
  TT && emp 
|--
  “ (TripleOutputsPrefix ls rs (@List.nil Int) (0 : Int)) ” &&
  “ (TripleClosedFormBridge fvs pres) ” &&
  “ (TripleTablesBridge fvs pres) ” &&
  “ (TripleTablesPrefix fvs pres 200005) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 200005)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= 200005)) (PreH9 : (TripleTablesPrefix fvs pres i)) ,
  (TripleOutputsPrefix ls rs (@List.nil Int) (0 : Int))

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 200005)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= 200005)) (PreH9 : (TripleTablesPrefix fvs pres i)) ,
  (TripleClosedFormBridge fvs pres)

noncomputable def solver_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 200005)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= 200005)) (PreH9 : (TripleTablesPrefix fvs pres i)) ,
  (TripleTablesBridge fvs pres)

noncomputable def solver_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 200005)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= 200005)) (PreH9 : (TripleTablesPrefix fvs pres i)) ,
  (TripleTablesPrefix fvs pres 200005)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (int64Array.seg out (0 : Int) (i + 1) (outs ++ (((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) q)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
|--
  EX fvs_2 : (List Int), EX pres_2 : (List Int), EX outs_2 : (List Int),
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= q) ” &&
  “ (TripleTablesPrefix fvs_2 pres_2 200005) ” &&
  “ (TripleTablesBridge fvs_2 pres_2) ” &&
  “ (TripleClosedFormBridge fvs_2 pres_2) ” &&
  “ (TripleOutputsPrefix ls rs outs_2 (i + 1)) ”
  &&  (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.seg out (0 : Int) (i + 1) outs_2)
  ** (int64Array.undef_seg out (i + 1) q)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs_2)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres_2)
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  TT && emp 
|--
  “ (TripleOutputsPrefix ls rs (outs ++ (((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) :: (@List.nil Int))) (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (TripleOutputsPrefix ls rs (outs ++ (((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) :: (@List.nil Int))) (i + 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
|--
  EX outs_2 : (List Int), EX fvs_2 : (List Int), EX pres_2 : (List Int),
  “ (((@Zlength Int) (outs_2)) = q) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < q)) -> ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_lib.Spec  (Znth i_2 ls (0 : Int)) (Znth i_2 rs (0 : Int)) (Znth i_2 outs_2 (0 : Int)))) ” &&
  “ (TripleTablesBridge fvs_2 pres_2) ”
  &&  (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.full out q outs_2)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs_2)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres_2)
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  TT && emp 
|--
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < q)) -> ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_lib.Spec  (Znth i_2 ls (0 : Int)) (Znth i_2 rs (0 : Int)) (Znth i_2 outs (0 : Int)))) ” &&
  “ (((@Zlength Int) (outs)) = q) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < q)) -> ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_lib.Spec  (Znth i_2 ls (0 : Int)) (Znth i_2 rs (0 : Int)) (Znth i_2 outs (0 : Int))))

noncomputable def solver_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (((@Zlength Int) (outs)) = q)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) ,
forall (PreH1 : (1 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (((@Zlength Int) (ls)) = q)) (PreH4 : (((@Zlength Int) (rs)) = q)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((1 <= (Znth i ls (0 : Int))) ∧ ((Znth i ls (0 : Int)) < (Znth i rs (0 : Int)))) ∧ ((Znth i rs (0 : Int)) <= 200000)))) ,
  (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.undef_full ( &( "fv" ) ) 200005)
  ** (int64Array.undef_full ( &( "pre" ) ) 200005)
|--
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((1 <= (Znth i ls (0 : Int))) ∧ ((Znth i ls (0 : Int)) < (Znth i rs (0 : Int)))) ∧ ((Znth i rs (0 : Int)) <= 200000))) ”
  &&  (((( &( "fv" ) ) + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "fv" ) ) 1 200005)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.undef_full ( &( "pre" ) ) 200005)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) ,
forall (PreH1 : (1 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (((@Zlength Int) (ls)) = q)) (PreH4 : (((@Zlength Int) (rs)) = q)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((1 <= (Znth i ls (0 : Int))) ∧ ((Znth i ls (0 : Int)) < (Znth i rs (0 : Int)))) ∧ ((Znth i rs (0 : Int)) <= 200000)))) ,
  (((( &( "fv" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "fv" ) ) 1 200005)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.undef_full ( &( "pre" ) ) 200005)
|--
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((1 <= (Znth i ls (0 : Int))) ∧ ((Znth i ls (0 : Int)) < (Znth i rs (0 : Int)))) ∧ ((Znth i rs (0 : Int)) <= 200000))) ”
  &&  (((( &( "pre" ) ) + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg ( &( "pre" ) ) 1 200005)
  ** (((( &( "fv" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "fv" ) ) 1 200005)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ ((0 : Int) <= (Z.quot i 3)) ” &&
  “ ((Z.quot i 3) < i) ” &&
  “ (q <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (i < 200005) ” &&
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= 200005) ” &&
  “ (TripleTablesPrefix fvs pres i) ”
  &&  (((( &( "fv" ) ) + ((Z.quot i 3) * sizeof(INT)))) # Int |-> ((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int))))
  ** (intArray.missing_i ( &( "fv" ) ) (Z.quot i 3) (0 : Int) i fvs)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (intArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ ((0 : Int) <= (Z.quot i 3)) ” &&
  “ ((Z.quot i 3) < i) ” &&
  “ (q <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (i < 200005) ” &&
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= 200005) ” &&
  “ (TripleTablesPrefix fvs pres i) ”
  &&  (((( &( "fv" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ ((0 : Int) <= (Z.quot i 3)) ” &&
  “ ((Z.quot i 3) < i) ” &&
  “ (q <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (i < 200005) ” &&
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= 200005) ” &&
  “ (TripleTablesPrefix fvs pres i) ”
  &&  (((( &( "pre" ) ) + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((i - 1) - (0 : Int)) pres (0 : Int))))
  ** (int64Array.missing_i ( &( "pre" ) ) (i - 1) (0 : Int) i pres)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ ((0 : Int) <= (Z.quot i 3)) ” &&
  “ ((Z.quot i 3) < i) ” &&
  “ (q <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (i < 200005) ” &&
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= 200005) ” &&
  “ (TripleTablesPrefix fvs pres i) ”
  &&  (((( &( "fv" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))))
  ** (intArray.missing_i ( &( "fv" ) ) i (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)
  ** (int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ ((0 : Int) <= (Z.quot i 3)) ” &&
  “ ((Z.quot i 3) < i) ” &&
  “ (q <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (i < 200005) ” &&
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= 200005) ” &&
  “ (TripleTablesPrefix fvs pres i) ”
  &&  (((( &( "pre" ) ) + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg ( &( "pre" ) ) (i + 1) 200005)
  ** (intArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (intArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.undef_full out q)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
|--
  “ (i < q) ” &&
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (TripleTablesPrefix fvs pres 200005) ” &&
  “ (TripleTablesBridge fvs pres) ” &&
  “ (TripleClosedFormBridge fvs pres) ” &&
  “ (TripleOutputsPrefix ls rs outs i) ”
  &&  (((l + (i * sizeof(INT)))) # Int |-> ((Znth i ls (0 : Int))))
  ** (intArray.missing_i l i (0 : Int) q ls)
  ** (intArray.full r q rs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
|--
  “ (i < q) ” &&
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (TripleTablesPrefix fvs pres 200005) ” &&
  “ (TripleTablesBridge fvs pres) ” &&
  “ (TripleClosedFormBridge fvs pres) ” &&
  “ (TripleOutputsPrefix ls rs outs i) ”
  &&  (((( &( "fv" ) ) + ((Znth i ls (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i ls (0 : Int)) fvs (0 : Int))))
  ** (intArray.missing_i ( &( "fv" ) ) (Znth i ls (0 : Int)) (0 : Int) 200005 fvs)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
|--
  “ (i < q) ” &&
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (TripleTablesPrefix fvs pres 200005) ” &&
  “ (TripleTablesBridge fvs pres) ” &&
  “ (TripleClosedFormBridge fvs pres) ” &&
  “ (TripleOutputsPrefix ls rs outs i) ”
  &&  (((r + (i * sizeof(INT)))) # Int |-> ((Znth i rs (0 : Int))))
  ** (intArray.missing_i r i (0 : Int) q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (intArray.full l q ls)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (intArray.full l q ls)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
|--
  “ (i < q) ” &&
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (TripleTablesPrefix fvs pres 200005) ” &&
  “ (TripleTablesBridge fvs pres) ” &&
  “ (TripleClosedFormBridge fvs pres) ” &&
  “ (TripleOutputsPrefix ls rs outs i) ”
  &&  (((( &( "pre" ) ) + ((Znth i rs (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth i rs (0 : Int)) pres (0 : Int))))
  ** (int64Array.missing_i ( &( "pre" ) ) (Znth i rs (0 : Int)) (0 : Int) 200005 pres)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (intArray.full l q ls)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (intArray.full l q ls)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
|--
  “ (i < q) ” &&
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (TripleTablesPrefix fvs pres 200005) ” &&
  “ (TripleTablesBridge fvs pres) ” &&
  “ (TripleClosedFormBridge fvs pres) ” &&
  “ (TripleOutputsPrefix ls rs outs i) ”
  &&  (((l + (i * sizeof(INT)))) # Int |-> ((Znth i ls (0 : Int))))
  ** (intArray.missing_i l i (0 : Int) q ls)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (intArray.full l q ls)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
|--
  “ (i < q) ” &&
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (TripleTablesPrefix fvs pres 200005) ” &&
  “ (TripleTablesBridge fvs pres) ” &&
  “ (TripleClosedFormBridge fvs pres) ” &&
  “ (TripleOutputsPrefix ls rs outs i) ”
  &&  (((( &( "pre" ) ) + ((Znth i ls (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth i ls (0 : Int)) pres (0 : Int))))
  ** (int64Array.missing_i ( &( "pre" ) ) (Znth i ls (0 : Int)) (0 : Int) 200005 pres)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (int64Array.seg out (0 : Int) i outs)
  ** (int64Array.undef_seg out i q)
|--
  “ (i < q) ” &&
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (TripleTablesPrefix fvs pres 200005) ” &&
  “ (TripleTablesBridge fvs pres) ” &&
  “ (TripleClosedFormBridge fvs pres) ” &&
  “ (TripleOutputsPrefix ls rs outs i) ”
  &&  (((out + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg out (i + 1) q)
  ** (int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (intArray.full l q ls)
  ** (intArray.full r q rs)
  ** (intArray.full ( &( "fv" ) ) 200005 fvs)
  ** (int64Array.seg out (0 : Int) i outs)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_goal
