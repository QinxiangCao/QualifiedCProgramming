import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P055_276D_little_girl_and_maximum_xor_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) ,
forall (PreH1 : (1 <= l)) (PreH2 : (l <= r)) (PreH3 : (r <= 1000000000000000000)) ,
  ((( &( "x" ) )) # UInt64 |-> ((Z.lxor l r)))
  ** ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  ((( &( "x" ) )) # UInt64 |-> ((Z.lxor l r)))
  ** ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) ≠ (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  ((( &( "b" ) )) # Int |->_)
  ** ((( &( "x" ) )) # UInt64 |-> ((Z.lxor l r)))
  ** ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ (63 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 63) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (1 <= l)) (PreH2 : (l <= r)) (PreH3 : (r <= 1000000000000000000)) (PreH4 : ((0 : Int) < x)) (PreH5 : (x <= 18446744073709551615)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 63)) (PreH8 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ (b <= 63) ” &&
  “ ((0 : Int) <= b) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr x b) 1) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) (PreH5 : ((0 : Int) < x)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 63)) (PreH9 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((b - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (b - 1)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr x b) 1) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) (PreH5 : ((0 : Int) < x)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 63)) (PreH9 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) (PreH5 : ((0 : Int) < x)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 63)) (PreH9 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ (63 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 63) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b ≠ 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((b + 1) <= 63) ” &&
  “ ((0 : Int) <= (b + 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b ≠ 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((b + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (b + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b ≠ 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b ≠ 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) ≠ (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= 1000000000000000000) ” &&
  “ ((0 : Int) < (Z.lxor l r)) ” &&
  “ ((Z.lxor l r) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= 63) ” &&
  “ (63 <= 63) ” &&
  “ (HighestBitScan l r (Z.lxor l r) 63) ”
  &&  emp
) ∨
(
forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) ≠ (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (HighestBitScan l r (Z.lxor l r) 63) ” &&
  “ ((Z.lxor l r) <= 18446744073709551615) ” &&
  “ ((0 : Int) < (Z.lxor l r)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) ≠ (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  (HighestBitScan l r (Z.lxor l r) 63)

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) ≠ (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  ((Z.lxor l r) <= 18446744073709551615)

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) ≠ (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  ((0 : Int) < (Z.lxor l r))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr x b) 1) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) (PreH5 : ((0 : Int) < x)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 63)) (PreH9 : (HighestBitScan l r x b)) ,
  TT && emp 
|--
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= 1000000000000000000) ” &&
  “ ((0 : Int) < x) ” &&
  “ (x <= 18446744073709551615) ” &&
  “ ((0 : Int) <= (b - 1)) ” &&
  “ ((b - 1) <= 63) ” &&
  “ (HighestBitScan l r x (b - 1)) ”
  &&  emp
) ∨
(
forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr x b) 1) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) (PreH5 : ((0 : Int) < x)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 63)) (PreH9 : (HighestBitScan l r x b)) ,
  TT && emp 
|--
  “ (HighestBitScan l r x (b - 1)) ” &&
  “ ((0 : Int) <= (b - 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr x b) 1) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) (PreH5 : ((0 : Int) < x)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 63)) (PreH9 : (HighestBitScan l r x b)) ,
  (HighestBitScan l r x (b - 1))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr x b) 1) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) (PreH5 : ((0 : Int) < x)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 63)) (PreH9 : (HighestBitScan l r x b)) ,
  ((0 : Int) <= (b - 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b = 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  TT && emp 
|--
  “ (Spec l r (unsigned_last_nbits ((Z.lnot (0 : Int))) (64))) ”
  &&  emp
) ∨
(
forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b = 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  TT && emp 
|--
  “ (Spec l r (unsigned_last_nbits ((Z.lnot (0 : Int))) (64))) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b = 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  (Spec l r (unsigned_last_nbits ((Z.lnot (0 : Int))) (64)))

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b ≠ 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  TT && emp 
|--
  “ (Spec l r (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl 1 (b + 1))) (64)) - 1)) (64))) ”
  &&  emp
) ∨
(
forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b ≠ 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  TT && emp 
|--
  “ (Spec l r (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl 1 (b + 1))) (64)) - 1)) (64))) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b ≠ 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  (Spec l r (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl 1 (b + 1))) (64)) - 1)) (64)))

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (Spec l r (0 : Int)) ”
  &&  emp
) ∨
(
forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (Spec l r (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  (Spec l r (0 : Int))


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
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_goal
