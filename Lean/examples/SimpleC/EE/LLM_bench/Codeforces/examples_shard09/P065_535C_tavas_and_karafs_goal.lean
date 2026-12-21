import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P065_535C_tavas_and_karafs_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def height_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (i : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000000)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "i" ) )) # Int64 |-> (i))
|--
  “ ((A + ((i - 1) * B)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (A + ((i - 1) * B))) ”

noncomputable def height_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (i : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000000)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "i" ) )) # Int64 |-> (i))
|--
  “ (((i - 1) * B) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((i - 1) * B)) ”

noncomputable def height_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (i : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000000)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "i" ) )) # Int64 |-> (i))
|--
  “ ((i - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (i - 1)) ”

noncomputable def height_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (i : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000000)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "i" ) )) # Int64 |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def height_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (i : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000000)) ,
  TT && emp 
|--
  “ ((A + ((i - 1) * B)) = (A + ((i - 1) * B))) ”
  &&  emp

noncomputable def range_sum_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (r : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= 2000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (((r - l) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((r - l) + 1)) ”

noncomputable def range_sum_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (r : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= 2000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((r - l) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (r - l)) ”

noncomputable def range_sum_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (r : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= 2000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def range_sum_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (A + ((r - 1) * B)))) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)) ,
  ((( &( "cnt" ) )) # Int64 |-> (((r - l) + 1)))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((((retval + retval_2) * ((r - l) + 1)) ≠ (-9223372036854775808)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def range_sum_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (A + ((r - 1) * B)))) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)) ,
  ((( &( "cnt" ) )) # Int64 |-> (((r - l) + 1)))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (((retval + retval_2) * ((r - l) + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((retval + retval_2) * ((r - l) + 1))) ”

noncomputable def range_sum_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (A + ((r - 1) * B)))) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)) ,
  ((( &( "cnt" ) )) # Int64 |-> (((r - l) + 1)))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((retval + retval_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval + retval_2)) ”

noncomputable def range_sum_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (A + ((r - 1) * B)))) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)) ,
  ((( &( "cnt" ) )) # Int64 |-> (((r - l) + 1)))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def range_sum_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (A + ((r - 1) * B)))) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)) ,
  TT && emp 
|--
  “ ((Z.quot ((retval + retval_2) * ((r - l) + 1)) 2) = (Z.quot ((((A + ((l - 1) * B)) + A) + ((r - 1) * B)) * ((r - l) + 1)) 2)) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (A + ((r - 1) * B)))) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)) ,
  TT && emp 
|--
  “ ((Z.quot (((A + ((l - 1) * B)) + (A + ((r - 1) * B))) * ((r - l) + 1)) 2) = (Z.quot ((((A + ((l - 1) * B)) + A) + ((r - 1) * B)) * ((r - l) + 1)) 2)) ”
  &&  emp
)

noncomputable def range_sum_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (A + ((r - 1) * B)))) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)) ,
  ((Z.quot (((A + ((l - 1) * B)) + (A + ((r - 1) * B))) * ((r - l) + 1)) 2) = (Z.quot ((((A + ((l - 1) * B)) + A) + ((r - 1) * B)) * ((r - l) + 1)) 2))

noncomputable def range_sum_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (r : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= 2000000)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 2000000) ” &&
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= 2000000) ”
  &&  emp

noncomputable def range_sum_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (r : Int) (retval : Int) ,
forall (PreH1 : (retval = (A + ((l - 1) * B)))) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= r)) (PreH8 : (r <= 2000000)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= r) ” &&
  “ (r <= 2000000) ” &&
  “ (retval = (A + ((l - 1) * B))) ” &&
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= 2000000) ”
  &&  emp

noncomputable def answer_query_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def answer_query_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def answer_query_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((hi - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "lo" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((hi * 2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (hi * 2)) ”

noncomputable def answer_query_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((hi - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "lo" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def answer_query_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
)

noncomputable def answer_query_safety_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ”

noncomputable def answer_query_safety_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”

noncomputable def answer_query_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((((hi - lo) + 1) ≠ (-9223372036854775808)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def answer_query_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((hi - lo) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((hi - lo) + 1)) ”

noncomputable def answer_query_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((hi - lo) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (hi - lo)) ”

noncomputable def answer_query_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def answer_query_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def answer_query_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH2 : (retval <= t)) (PreH3 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH4 : (lo < hi)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= 1000000)) (PreH11 : (1 <= t)) (PreH12 : (t <= 1000000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 1000000)) (PreH15 : (l <= lo)) (PreH16 : (lo <= ans)) (PreH17 : (ans <= hi)) (PreH18 : (hi <= 2000000)) (PreH19 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((t * m) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (t * m)) ”

noncomputable def answer_query_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”

noncomputable def answer_query_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def answer_query_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
)

noncomputable def answer_query_safety_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ”

noncomputable def answer_query_safety_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”

noncomputable def answer_query_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def answer_query_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) ,
  TT && emp 
|--
  EX ans : Int,
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= l) ” &&
  “ (l <= 2000000) ” &&
  “ (l <= ans) ” &&
  “ (ans <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) ,
  TT && emp 
|--
  EX ans : Int,
  “ (l <= l) ” &&
  “ (l <= 2000000) ” &&
  “ (l <= ans) ” &&
  “ (ans <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans) ”
  &&  emp
)

noncomputable def answer_query_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((hi - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= (hi * 2)) ” &&
  “ ((hi * 2) <= 2000000) ” &&
  “ (l <= ans_2) ” &&
  “ (ans_2 <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((hi - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (l <= (hi * 2)) ” &&
  “ ((hi * 2) <= 2000000) ” &&
  “ (l <= ans_2) ” &&
  “ (ans_2 <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
)

noncomputable def answer_query_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((hi - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= l) ” &&
  “ (l <= ans_2) ” &&
  “ (ans_2 <= hi) ” &&
  “ (hi <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((hi - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (l <= l) ” &&
  “ (l <= ans_2) ” &&
  “ (ans_2 <= hi) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
)

noncomputable def answer_query_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= 1000000)) (PreH7 : (1 <= t)) (PreH8 : (t <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (l <= lo)) (PreH12 : (lo <= ans)) (PreH13 : (ans <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= lo) ” &&
  “ (lo <= ans_2) ” &&
  “ (ans_2 <= hi) ” &&
  “ (hi <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= 1000000)) (PreH7 : (1 <= t)) (PreH8 : (t <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (l <= lo)) (PreH12 : (lo <= ans)) (PreH13 : (ans <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (lo <= ans_2) ” &&
  “ (ans_2 <= hi) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
)

noncomputable def answer_query_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 <= (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= ans_2) ” &&
  “ (ans_2 <= hi) ” &&
  “ (hi <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 <= (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (l <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= ans_2) ” &&
  “ (ans_2 <= hi) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
)

noncomputable def answer_query_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= lo) ” &&
  “ (lo <= ans_2) ” &&
  “ (ans_2 <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (lo <= ans_2) ” &&
  “ (ans_2 <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
)

noncomputable def answer_query_entail_wit_5_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= lo) ” &&
  “ (lo <= ans_2) ” &&
  “ (ans_2 <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (lo <= ans_2) ” &&
  “ (ans_2 <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
)

noncomputable def answer_query_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  “ ((-1) <= lo) ” &&
  “ (lo <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) lo) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) lo) ”
  &&  emp
)

noncomputable def answer_query_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) lo)

noncomputable def answer_query_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) ,
  TT && emp 
|--
  “ ((-1) <= (-1)) ” &&
  “ ((-1) <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) (-1)) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) ,
  TT && emp 
|--
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) (-1)) ”
  &&  emp
)

noncomputable def answer_query_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) ,
  (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) (-1))

noncomputable def answer_query_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= 1000000)) (PreH7 : (1 <= t)) (PreH8 : (t <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 2000000) ” &&
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ”
  &&  emp

noncomputable def answer_query_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (hi : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= 1000000)) (PreH7 : (1 <= t)) (PreH8 : (t <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (l <= hi)) (PreH12 : (hi <= 2000000)) (PreH13 : (l <= ans)) (PreH14 : (ans <= 2000000)) (PreH15 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= hi) ” &&
  “ (hi <= 2000000) ” &&
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= hi) ” &&
  “ (hi <= 2000000) ” &&
  “ (l <= ans) ” &&
  “ (ans <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans) ”
  &&  emp

noncomputable def answer_query_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 2000000) ” &&
  “ (1 <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= 9223372036854775807)) (PreH2 : (lo <= 9223372036854775807)) (PreH3 : (m <= 9223372036854775807)) (PreH4 : (t <= 9223372036854775807)) (PreH5 : (l <= 9223372036854775807)) (PreH6 : (B <= 9223372036854775807)) (PreH7 : (A <= 9223372036854775807)) (PreH8 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807)) (PreH9 : (hi >= (-9223372036854775808))) (PreH10 : (lo >= (-9223372036854775808))) (PreH11 : (m >= (-9223372036854775808))) (PreH12 : (t >= (-9223372036854775808))) (PreH13 : (l >= (-9223372036854775808))) (PreH14 : (B >= (-9223372036854775808))) (PreH15 : (A >= (-9223372036854775808))) (PreH16 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= (-9223372036854775808))) (PreH17 : (lo < hi)) (PreH18 : (1 <= A)) (PreH19 : (A <= 1000000)) (PreH20 : (1 <= B)) (PreH21 : (B <= 1000000)) (PreH22 : (1 <= l)) (PreH23 : (l <= 1000000)) (PreH24 : (1 <= t)) (PreH25 : (t <= 1000000)) (PreH26 : (1 <= m)) (PreH27 : (m <= 1000000)) (PreH28 : (l <= lo)) (PreH29 : (lo <= ans)) (PreH30 : (ans <= hi)) (PreH31 : (hi <= 2000000)) (PreH32 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (1 <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 2000000) ”
)

noncomputable def answer_query_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= 9223372036854775807)) (PreH2 : (lo <= 9223372036854775807)) (PreH3 : (m <= 9223372036854775807)) (PreH4 : (t <= 9223372036854775807)) (PreH5 : (l <= 9223372036854775807)) (PreH6 : (B <= 9223372036854775807)) (PreH7 : (A <= 9223372036854775807)) (PreH8 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807)) (PreH9 : (hi >= (-9223372036854775808))) (PreH10 : (lo >= (-9223372036854775808))) (PreH11 : (m >= (-9223372036854775808))) (PreH12 : (t >= (-9223372036854775808))) (PreH13 : (l >= (-9223372036854775808))) (PreH14 : (B >= (-9223372036854775808))) (PreH15 : (A >= (-9223372036854775808))) (PreH16 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= (-9223372036854775808))) (PreH17 : (lo < hi)) (PreH18 : (1 <= A)) (PreH19 : (A <= 1000000)) (PreH20 : (1 <= B)) (PreH21 : (B <= 1000000)) (PreH22 : (1 <= l)) (PreH23 : (l <= 1000000)) (PreH24 : (1 <= t)) (PreH25 : (t <= 1000000)) (PreH26 : (1 <= m)) (PreH27 : (m <= 1000000)) (PreH28 : (l <= lo)) (PreH29 : (lo <= ans)) (PreH30 : (ans <= hi)) (PreH31 : (hi <= 2000000)) (PreH32 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (1 <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”

noncomputable def answer_query_partial_solve_wit_3_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= 9223372036854775807)) (PreH2 : (lo <= 9223372036854775807)) (PreH3 : (m <= 9223372036854775807)) (PreH4 : (t <= 9223372036854775807)) (PreH5 : (l <= 9223372036854775807)) (PreH6 : (B <= 9223372036854775807)) (PreH7 : (A <= 9223372036854775807)) (PreH8 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807)) (PreH9 : (hi >= (-9223372036854775808))) (PreH10 : (lo >= (-9223372036854775808))) (PreH11 : (m >= (-9223372036854775808))) (PreH12 : (t >= (-9223372036854775808))) (PreH13 : (l >= (-9223372036854775808))) (PreH14 : (B >= (-9223372036854775808))) (PreH15 : (A >= (-9223372036854775808))) (PreH16 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= (-9223372036854775808))) (PreH17 : (lo < hi)) (PreH18 : (1 <= A)) (PreH19 : (A <= 1000000)) (PreH20 : (1 <= B)) (PreH21 : (B <= 1000000)) (PreH22 : (1 <= l)) (PreH23 : (l <= 1000000)) (PreH24 : (1 <= t)) (PreH25 : (t <= 1000000)) (PreH26 : (1 <= m)) (PreH27 : (m <= 1000000)) (PreH28 : (l <= lo)) (PreH29 : (lo <= ans)) (PreH30 : (ans <= hi)) (PreH31 : (hi <= 2000000)) (PreH32 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 2000000) ”

noncomputable def answer_query_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 2000000) ” &&
  “ (lo < hi) ” &&
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= lo) ” &&
  “ (lo <= ans) ” &&
  “ (ans <= hi) ” &&
  “ (hi <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans) ”
  &&  emp

noncomputable def answer_query_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  answer_query_partial_solve_wit_3_pure (programVariables := programVariables) -> answer_query_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def answer_query_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= t)) (PreH2 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (l <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (hi <= 9223372036854775807)) (PreH2 : (lo <= 9223372036854775807)) (PreH3 : (m <= 9223372036854775807)) (PreH4 : (t <= 9223372036854775807)) (PreH5 : (l <= 9223372036854775807)) (PreH6 : (B <= 9223372036854775807)) (PreH7 : (A <= 9223372036854775807)) (PreH8 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807)) (PreH9 : (hi >= (-9223372036854775808))) (PreH10 : (lo >= (-9223372036854775808))) (PreH11 : (m >= (-9223372036854775808))) (PreH12 : (t >= (-9223372036854775808))) (PreH13 : (l >= (-9223372036854775808))) (PreH14 : (B >= (-9223372036854775808))) (PreH15 : (A >= (-9223372036854775808))) (PreH16 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= (-9223372036854775808))) (PreH17 : (retval <= t)) (PreH18 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH19 : (lo < hi)) (PreH20 : (1 <= A)) (PreH21 : (A <= 1000000)) (PreH22 : (1 <= B)) (PreH23 : (B <= 1000000)) (PreH24 : (1 <= l)) (PreH25 : (l <= 1000000)) (PreH26 : (1 <= t)) (PreH27 : (t <= 1000000)) (PreH28 : (1 <= m)) (PreH29 : (m <= 1000000)) (PreH30 : (l <= lo)) (PreH31 : (lo <= ans)) (PreH32 : (ans <= hi)) (PreH33 : (hi <= 2000000)) (PreH34 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (l <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
)

noncomputable def answer_query_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (hi <= 9223372036854775807)) (PreH2 : (lo <= 9223372036854775807)) (PreH3 : (m <= 9223372036854775807)) (PreH4 : (t <= 9223372036854775807)) (PreH5 : (l <= 9223372036854775807)) (PreH6 : (B <= 9223372036854775807)) (PreH7 : (A <= 9223372036854775807)) (PreH8 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807)) (PreH9 : (hi >= (-9223372036854775808))) (PreH10 : (lo >= (-9223372036854775808))) (PreH11 : (m >= (-9223372036854775808))) (PreH12 : (t >= (-9223372036854775808))) (PreH13 : (l >= (-9223372036854775808))) (PreH14 : (B >= (-9223372036854775808))) (PreH15 : (A >= (-9223372036854775808))) (PreH16 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= (-9223372036854775808))) (PreH17 : (retval <= t)) (PreH18 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH19 : (lo < hi)) (PreH20 : (1 <= A)) (PreH21 : (A <= 1000000)) (PreH22 : (1 <= B)) (PreH23 : (B <= 1000000)) (PreH24 : (1 <= l)) (PreH25 : (l <= 1000000)) (PreH26 : (1 <= t)) (PreH27 : (t <= 1000000)) (PreH28 : (1 <= m)) (PreH29 : (m <= 1000000)) (PreH30 : (l <= lo)) (PreH31 : (lo <= ans)) (PreH32 : (ans <= hi)) (PreH33 : (hi <= 2000000)) (PreH34 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (l <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”

noncomputable def answer_query_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= t)) (PreH2 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 2000000) ” &&
  “ (retval <= t) ” &&
  “ (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B))) ” &&
  “ (lo < hi) ” &&
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= lo) ” &&
  “ (lo <= ans) ” &&
  “ (ans <= hi) ” &&
  “ (hi <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans) ”
  &&  emp

noncomputable def answer_query_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  answer_query_partial_solve_wit_4_pure (programVariables := programVariables) -> answer_query_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth i queries __default))) <= 1000000)))) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((Znth i left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ ((Znth i times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ ((Znth i maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qt" ) )) # Ptr |-> (qt))
  ** ((( &( "qm" ) )) # Ptr |-> (qm))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.full ql n left_limits)
  ** (int64Array.full qt n times)
  ** (int64Array.full qm n maxima)
  ** (int64Array.full_shape out n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i left_limits (0 : Int))) ((Znth i times (0 : Int))))) ((Znth i maxima (0 : Int)))) retval)) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH12 : (((@Zlength Int) (left_limits)) = n)) (PreH13 : (((@Zlength Int) (times)) = n)) (PreH14 : (((@Zlength Int) (maxima)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Int) (result)) = i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.seg out (0 : Int) (i + 1) (result ++ (retval :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) n)
  ** (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qt" ) )) # Ptr |-> (qt))
  ** ((( &( "qm" ) )) # Ptr |-> (qm))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i left_limits (0 : Int))) ((Znth i times (0 : Int))))) ((Znth i maxima (0 : Int)))) retval)) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH12 : (((@Zlength Int) (left_limits)) = n)) (PreH13 : (((@Zlength Int) (times)) = n)) (PreH14 : (((@Zlength Int) (maxima)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Int) (result)) = i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.seg out (0 : Int) (i + 1) (result ++ (retval :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) n)
  ** (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qt" ) )) # Ptr |-> (qt))
  ** ((( &( "qm" ) )) # Ptr |-> (qm))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth i queries __default))) <= 1000000)))) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((Znth i left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ ((Znth i times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ ((Znth i maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))))) ,
  (int64Array.full ql n left_limits)
  ** (int64Array.full qt n times)
  ** (int64Array.full qm n maxima)
  ** (int64Array.full_shape out n)
|--
  EX result : (List Int),
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength ((Int × Int) × Int)) (queries))) ” &&
  “ (((@Zlength Int) (left_limits)) = n) ” &&
  “ (((@Zlength Int) (times)) = n) ” &&
  “ (((@Zlength Int) (maxima)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default)))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (result)) = (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int)))) ”
  &&  (int64Array.full ql n left_limits)
  ** (int64Array.full qt n times)
  ** (int64Array.full qm n maxima)
  ** (int64Array.seg out (0 : Int) (0 : Int) result)
  ** (int64Array.undef_seg out (0 : Int) n)
) ∨
(
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (n : Int) (out : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth i queries __default))) <= 1000000)))) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((Znth i left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ ((Znth i times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ ((Znth i maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))))) ,
  (int64Array.full_shape out n)
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (QueryAnswer A B (Znth k queries __default) (Znth k (@List.nil Int) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  (int64Array.undef_seg out (0 : Int) n)
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (n : Int) (out : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth i queries __default))) <= 1000000)))) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((Znth i left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ ((Znth i times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ ((Znth i maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))))) ,
  (int64Array.full_shape out n)
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (QueryAnswer A B (Znth k queries __default) (Znth k (@List.nil Int) (0 : Int)))) ”

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (n : Int) (out : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth i queries __default))) <= 1000000)))) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((Znth i left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ ((Znth i times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ ((Znth i maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))))) ,
  (int64Array.full_shape out n)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (n : Int) (out : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth i queries __default))) <= 1000000)))) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((Znth i left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ ((Znth i times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ ((Znth i maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))))) ,
  (int64Array.full_shape out n)
|--
  (int64Array.undef_seg out (0 : Int) n)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i left_limits (0 : Int))) ((Znth i times (0 : Int))))) ((Znth i maxima (0 : Int)))) retval)) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH12 : (((@Zlength Int) (left_limits)) = n)) (PreH13 : (((@Zlength Int) (times)) = n)) (PreH14 : (((@Zlength Int) (maxima)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Int) (result)) = i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.seg out (0 : Int) (i + 1) (result ++ (retval :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) n)
  ** (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
|--
  EX result_2 : (List Int),
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength ((Int × Int) × Int)) (queries))) ” &&
  “ (((@Zlength Int) (left_limits)) = n) ” &&
  “ (((@Zlength Int) (times)) = n) ” &&
  “ (((@Zlength Int) (maxima)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default)))))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (result_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (QueryAnswer A B (Znth k queries __default) (Znth k result_2 (0 : Int)))) ”
  &&  (int64Array.full ql n left_limits)
  ** (int64Array.full qt n times)
  ** (int64Array.full qm n maxima)
  ** (int64Array.seg out (0 : Int) (i + 1) result_2)
  ** (int64Array.undef_seg out (i + 1) n)
) ∨
(
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (n : Int) (result : (List Int)) (i : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i left_limits (0 : Int))) ((Znth i times (0 : Int))))) ((Znth i maxima (0 : Int)))) retval)) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH12 : (((@Zlength Int) (left_limits)) = n)) (PreH13 : (((@Zlength Int) (times)) = n)) (PreH14 : (((@Zlength Int) (maxima)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Int) (result)) = i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (QueryAnswer A B (Znth k queries __default) (Znth k (result ++ (retval :: (@List.nil Int))) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((result ++ (retval :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (n : Int) (result : (List Int)) (i : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i left_limits (0 : Int))) ((Znth i times (0 : Int))))) ((Znth i maxima (0 : Int)))) retval)) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH12 : (((@Zlength Int) (left_limits)) = n)) (PreH13 : (((@Zlength Int) (times)) = n)) (PreH14 : (((@Zlength Int) (maxima)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Int) (result)) = i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (QueryAnswer A B (Znth k queries __default) (Znth k (result ++ (retval :: (@List.nil Int))) (0 : Int))))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (n : Int) (result : (List Int)) (i : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i left_limits (0 : Int))) ((Znth i times (0 : Int))))) ((Znth i maxima (0 : Int)))) retval)) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH12 : (((@Zlength Int) (left_limits)) = n)) (PreH13 : (((@Zlength Int) (times)) = n)) (PreH14 : (((@Zlength Int) (maxima)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Int) (result)) = i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (((@Zlength Int) ((result ++ (retval :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (result)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.full ql n left_limits)
  ** (int64Array.full qt n times)
  ** (int64Array.full qm n maxima)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)
|--
  EX result_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib.Spec  A B queries result_2) ”
  &&  (int64Array.full ql n left_limits)
  ** (int64Array.full qt n times)
  ** (int64Array.full qm n maxima)
  ** (int64Array.full out n result_2)
) ∨
(
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (n : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (result)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib.Spec  A B queries result) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (n : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (result)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib.Spec  A B queries result)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (result)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.full ql n left_limits)
  ** (int64Array.full qt n times)
  ** (int64Array.full qm n maxima)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)
|--
  “ (i < n) ” &&
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength ((Int × Int) × Int)) (queries))) ” &&
  “ (((@Zlength Int) (left_limits)) = n) ” &&
  “ (((@Zlength Int) (times)) = n) ” &&
  “ (((@Zlength Int) (maxima)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (result)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int)))) ”
  &&  (((ql + (i * sizeof(INT64)))) # Int64 |-> ((Znth i left_limits (0 : Int))))
  ** (int64Array.missing_i ql i (0 : Int) n left_limits)
  ** (int64Array.full qt n times)
  ** (int64Array.full qm n maxima)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (result)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.full ql n left_limits)
  ** (int64Array.full qt n times)
  ** (int64Array.full qm n maxima)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)
|--
  “ (i < n) ” &&
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength ((Int × Int) × Int)) (queries))) ” &&
  “ (((@Zlength Int) (left_limits)) = n) ” &&
  “ (((@Zlength Int) (times)) = n) ” &&
  “ (((@Zlength Int) (maxima)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (result)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int)))) ”
  &&  (((qt + (i * sizeof(INT64)))) # Int64 |-> ((Znth i times (0 : Int))))
  ** (int64Array.missing_i qt i (0 : Int) n times)
  ** (int64Array.full ql n left_limits)
  ** (int64Array.full qm n maxima)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (result)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** (int64Array.full qm n maxima)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)
|--
  “ (i < n) ” &&
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength ((Int × Int) × Int)) (queries))) ” &&
  “ (((@Zlength Int) (left_limits)) = n) ” &&
  “ (((@Zlength Int) (times)) = n) ” &&
  “ (((@Zlength Int) (maxima)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (result)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int)))) ”
  &&  (((qm + (i * sizeof(INT64)))) # Int64 |-> ((Znth i maxima (0 : Int))))
  ** (int64Array.missing_i qm i (0 : Int) n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)

noncomputable def solver_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (result)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qt" ) )) # Ptr |-> (qt))
  ** ((( &( "qm" ) )) # Ptr |-> (qm))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)
|--
  “ ((Znth i maxima (0 : Int)) <= 1000000) ” &&
  “ (1 <= (Znth i maxima (0 : Int))) ” &&
  “ ((Znth i times (0 : Int)) <= 1000000) ” &&
  “ (1 <= (Znth i times (0 : Int))) ” &&
  “ ((Znth i left_limits (0 : Int)) <= 1000000) ” &&
  “ (1 <= (Znth i left_limits (0 : Int))) ”
) ∨
(
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (B <= 9223372036854775807)) (PreH2 : (A <= 9223372036854775807)) (PreH3 : (B >= (-9223372036854775808))) (PreH4 : (A >= (-9223372036854775808))) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH17 : (((@Zlength Int) (left_limits)) = n)) (PreH18 : (((@Zlength Int) (times)) = n)) (PreH19 : (((@Zlength Int) (maxima)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Int) (result)) = i)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qt" ) )) # Ptr |-> (qt))
  ** ((( &( "qm" ) )) # Ptr |-> (qm))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)
|--
  “ (1 <= (Znth i left_limits (0 : Int))) ” &&
  “ ((Znth i left_limits (0 : Int)) <= 1000000) ” &&
  “ (1 <= (Znth i times (0 : Int))) ” &&
  “ ((Znth i times (0 : Int)) <= 1000000) ” &&
  “ (1 <= (Znth i maxima (0 : Int))) ” &&
  “ ((Znth i maxima (0 : Int)) <= 1000000) ”
)

noncomputable def solver_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (B <= 9223372036854775807)) (PreH2 : (A <= 9223372036854775807)) (PreH3 : (B >= (-9223372036854775808))) (PreH4 : (A >= (-9223372036854775808))) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH17 : (((@Zlength Int) (left_limits)) = n)) (PreH18 : (((@Zlength Int) (times)) = n)) (PreH19 : (((@Zlength Int) (maxima)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Int) (result)) = i)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qt" ) )) # Ptr |-> (qt))
  ** ((( &( "qm" ) )) # Ptr |-> (qm))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)
|--
  “ (1 <= (Znth i left_limits (0 : Int))) ”

noncomputable def solver_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (B <= 9223372036854775807)) (PreH2 : (A <= 9223372036854775807)) (PreH3 : (B >= (-9223372036854775808))) (PreH4 : (A >= (-9223372036854775808))) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH17 : (((@Zlength Int) (left_limits)) = n)) (PreH18 : (((@Zlength Int) (times)) = n)) (PreH19 : (((@Zlength Int) (maxima)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Int) (result)) = i)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qt" ) )) # Ptr |-> (qt))
  ** ((( &( "qm" ) )) # Ptr |-> (qm))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)
|--
  “ ((Znth i left_limits (0 : Int)) <= 1000000) ”

noncomputable def solver_partial_solve_wit_4_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (B <= 9223372036854775807)) (PreH2 : (A <= 9223372036854775807)) (PreH3 : (B >= (-9223372036854775808))) (PreH4 : (A >= (-9223372036854775808))) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH17 : (((@Zlength Int) (left_limits)) = n)) (PreH18 : (((@Zlength Int) (times)) = n)) (PreH19 : (((@Zlength Int) (maxima)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Int) (result)) = i)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qt" ) )) # Ptr |-> (qt))
  ** ((( &( "qm" ) )) # Ptr |-> (qm))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)
|--
  “ (1 <= (Znth i times (0 : Int))) ”

noncomputable def solver_partial_solve_wit_4_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (B <= 9223372036854775807)) (PreH2 : (A <= 9223372036854775807)) (PreH3 : (B >= (-9223372036854775808))) (PreH4 : (A >= (-9223372036854775808))) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH17 : (((@Zlength Int) (left_limits)) = n)) (PreH18 : (((@Zlength Int) (times)) = n)) (PreH19 : (((@Zlength Int) (maxima)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Int) (result)) = i)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qt" ) )) # Ptr |-> (qt))
  ** ((( &( "qm" ) )) # Ptr |-> (qm))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)
|--
  “ ((Znth i times (0 : Int)) <= 1000000) ”

noncomputable def solver_partial_solve_wit_4_pure_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (B <= 9223372036854775807)) (PreH2 : (A <= 9223372036854775807)) (PreH3 : (B >= (-9223372036854775808))) (PreH4 : (A >= (-9223372036854775808))) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH17 : (((@Zlength Int) (left_limits)) = n)) (PreH18 : (((@Zlength Int) (times)) = n)) (PreH19 : (((@Zlength Int) (maxima)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Int) (result)) = i)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qt" ) )) # Ptr |-> (qt))
  ** ((( &( "qm" ) )) # Ptr |-> (qm))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)
|--
  “ (1 <= (Znth i maxima (0 : Int))) ”

noncomputable def solver_partial_solve_wit_4_pure_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (B <= 9223372036854775807)) (PreH2 : (A <= 9223372036854775807)) (PreH3 : (B >= (-9223372036854775808))) (PreH4 : (A >= (-9223372036854775808))) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH17 : (((@Zlength Int) (left_limits)) = n)) (PreH18 : (((@Zlength Int) (times)) = n)) (PreH19 : (((@Zlength Int) (maxima)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Int) (result)) = i)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qt" ) )) # Ptr |-> (qt))
  ** ((( &( "qm" ) )) # Ptr |-> (qm))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)
|--
  “ ((Znth i maxima (0 : Int)) <= 1000000) ”

noncomputable def solver_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (result)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)
|--
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= (Znth i left_limits (0 : Int))) ” &&
  “ ((Znth i left_limits (0 : Int)) <= 1000000) ” &&
  “ (1 <= (Znth i times (0 : Int))) ” &&
  “ ((Znth i times (0 : Int)) <= 1000000) ” &&
  “ (1 <= (Znth i maxima (0 : Int))) ” &&
  “ ((Znth i maxima (0 : Int)) <= 1000000) ” &&
  “ (i < n) ” &&
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength ((Int × Int) × Int)) (queries))) ” &&
  “ (((@Zlength Int) (left_limits)) = n) ” &&
  “ (((@Zlength Int) (times)) = n) ” &&
  “ (((@Zlength Int) (maxima)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (result)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int)))) ”
  &&  (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_4_pure (programVariables := programVariables) -> solver_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i left_limits (0 : Int))) ((Znth i times (0 : Int))))) ((Znth i maxima (0 : Int)))) retval)) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH12 : (((@Zlength Int) (left_limits)) = n)) (PreH13 : (((@Zlength Int) (times)) = n)) (PreH14 : (((@Zlength Int) (maxima)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Int) (result)) = i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i n)
|--
  “ ((-1) <= retval) ” &&
  “ (retval <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i left_limits (0 : Int))) ((Znth i times (0 : Int))))) ((Znth i maxima (0 : Int)))) retval) ” &&
  “ (i < n) ” &&
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength ((Int × Int) × Int)) (queries))) ” &&
  “ (((@Zlength Int) (left_limits)) = n) ” &&
  “ (((@Zlength Int) (times)) = n) ” &&
  “ (((@Zlength Int) (maxima)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (result)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int)))) ”
  &&  (((out + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg out (i + 1) n)
  ** (int64Array.full qm n maxima)
  ** (int64Array.full qt n times)
  ** (int64Array.full ql n left_limits)
  ** (int64Array.seg out (0 : Int) i result)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_height_safety_wit_1 : height_safety_wit_1 (programVariables := programVariables)
  proof_of_height_safety_wit_2 : height_safety_wit_2 (programVariables := programVariables)
  proof_of_height_safety_wit_3 : height_safety_wit_3 (programVariables := programVariables)
  proof_of_height_safety_wit_4 : height_safety_wit_4 (programVariables := programVariables)
  proof_of_height_return_wit_1 : height_return_wit_1 (programVariables := programVariables)
  proof_of_range_sum_safety_wit_1 : range_sum_safety_wit_1 (programVariables := programVariables)
  proof_of_range_sum_safety_wit_2 : range_sum_safety_wit_2 (programVariables := programVariables)
  proof_of_range_sum_safety_wit_3 : range_sum_safety_wit_3 (programVariables := programVariables)
  proof_of_range_sum_safety_wit_4 : range_sum_safety_wit_4 (programVariables := programVariables)
  proof_of_range_sum_safety_wit_5 : range_sum_safety_wit_5 (programVariables := programVariables)
  proof_of_range_sum_safety_wit_6 : range_sum_safety_wit_6 (programVariables := programVariables)
  proof_of_range_sum_safety_wit_7 : range_sum_safety_wit_7 (programVariables := programVariables)
  proof_of_range_sum_partial_solve_wit_1 : range_sum_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_range_sum_partial_solve_wit_2 : range_sum_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_1 : answer_query_safety_wit_1 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_2 : answer_query_safety_wit_2 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_3 : answer_query_safety_wit_3 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_4 : answer_query_safety_wit_4 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_6 : answer_query_safety_wit_6 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_7 : answer_query_safety_wit_7 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_8 : answer_query_safety_wit_8 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_9 : answer_query_safety_wit_9 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_10 : answer_query_safety_wit_10 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_11 : answer_query_safety_wit_11 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_12 : answer_query_safety_wit_12 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_13 : answer_query_safety_wit_13 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_15 : answer_query_safety_wit_15 (programVariables := programVariables)
  proof_of_answer_query_partial_solve_wit_1 : answer_query_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_answer_query_partial_solve_wit_2 : answer_query_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_answer_query_partial_solve_wit_3 : answer_query_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_answer_query_partial_solve_wit_4 : answer_query_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_range_sum_return_wit_1 : range_sum_return_wit_1 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_5 : answer_query_safety_wit_5 (programVariables := programVariables)
  proof_of_answer_query_safety_wit_14 : answer_query_safety_wit_14 (programVariables := programVariables)
  proof_of_answer_query_entail_wit_1 : answer_query_entail_wit_1 (programVariables := programVariables)
  proof_of_answer_query_entail_wit_2 : answer_query_entail_wit_2 (programVariables := programVariables)
  proof_of_answer_query_entail_wit_3 : answer_query_entail_wit_3 (programVariables := programVariables)
  proof_of_answer_query_entail_wit_4 : answer_query_entail_wit_4 (programVariables := programVariables)
  proof_of_answer_query_entail_wit_5_1 : answer_query_entail_wit_5_1 (programVariables := programVariables)
  proof_of_answer_query_entail_wit_5_2 : answer_query_entail_wit_5_2 (programVariables := programVariables)
  proof_of_answer_query_entail_wit_5_3 : answer_query_entail_wit_5_3 (programVariables := programVariables)
  proof_of_answer_query_return_wit_1 : answer_query_return_wit_1 (programVariables := programVariables)
  proof_of_answer_query_return_wit_2 : answer_query_return_wit_2 (programVariables := programVariables)
  proof_of_answer_query_partial_solve_wit_3_pure : answer_query_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_answer_query_partial_solve_wit_4_pure : answer_query_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4_pure : solver_partial_solve_wit_4_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal
