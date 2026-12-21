import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P078_1967B2_reverse_card_hard_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def gcd_int_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((( &( "t" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "b" ) )) # Int |-> (b_2))
|--
  “ ((a_2 ≠ (INT_MIN)) ∨ (b_2 ≠ (-1))) ” &&
  “ (b_2 ≠ (0 : Int)) ”

noncomputable def gcd_int_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (1 <= a)) (PreH2 : (a <= 2000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 2000000)) ,
  TT && emp 
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 2000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 2000000) ” &&
  “ ((RCgcd (a) (b)) = (RCgcd (a) (b))) ”
  &&  emp

noncomputable def gcd_int_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) <= b_2) ” &&
  “ (b_2 <= 2000000) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ” &&
  “ ((Z.rem a_2 b_2) <= 2000000) ” &&
  “ ((RCgcd (b_2) ((Z.rem a_2 b_2))) = (RCgcd (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((RCgcd (b_2) ((Z.rem a_2 b_2))) = (RCgcd (a) (b))) ” &&
  “ ((Z.rem a_2 b_2) <= 2000000) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ”
  &&  emp
)

noncomputable def gcd_int_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((RCgcd (b_2) ((Z.rem a_2 b_2))) = (RCgcd (a) (b)))

noncomputable def gcd_int_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((Z.rem a_2 b_2) <= 2000000)

noncomputable def gcd_int_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.rem a_2 b_2))

noncomputable def gcd_int_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (a_2 = (RCgcd (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (a_2 = (RCgcd (a) (b))) ”
  &&  emp
)

noncomputable def gcd_int_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 = (0 : Int))) ,
  (a_2 = (RCgcd (a) (b)))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)) ,
  ((( &( "ans" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)) ,
  ((( &( "p" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (ans : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)) (PreH5 : (1 <= p)) (PreH6 : (p <= 1415)) (PreH7 : ((0 : Int) <= ans)) (PreH8 : (ans <= (2000000 * ((p - 1) * 1415)))) (PreH9 : (RCProgress n m p 1 ans)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((p * p) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (p * p)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (ans : Int) ,
forall (PreH1 : ((p * p) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((0 : Int) <= ans)) (PreH9 : (ans <= (2000000 * ((p - 1) * 1415)))) (PreH10 : (RCProgress n m p 1 ans)) ,
  ((( &( "q" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)) (PreH5 : (1 <= p)) (PreH6 : (p <= 1415)) (PreH7 : ((p * p) < n)) (PreH8 : (1 <= q)) (PreH9 : (q <= 1415)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH12 : (RCProgress n m p q ans)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((q * q) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (q * q)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : (retval = (RCgcd (p) (q)))) (PreH2 : ((q * q) < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 2000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= 1415)) (PreH9 : ((p * p) < n)) (PreH10 : (1 <= q)) (PreH11 : (q <= 1415)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH14 : (RCProgress n m p q ans)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((n ≠ (INT_MIN)) ∨ (p ≠ (-1))) ” &&
  “ (p ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH15 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((m ≠ (INT_MIN)) ∨ (q ≠ (-1))) ” &&
  “ (q ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH15 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((n ≠ (INT_MIN)) ∨ (p ≠ (-1))) ” &&
  “ (p ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((m ≠ (INT_MIN)) ∨ (q ≠ (-1))) ” &&
  “ (q ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot n p)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((ans + (Z.quot (Z.quot n p) (p + q))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ans + (Z.quot (Z.quot n p) (p + q)))) ”
) ∨
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot n p)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((ans + (Z.quot (Z.quot n p) (p + q))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ans + (Z.quot (Z.quot n p) (p + q)))) ”
)

noncomputable def solver_safety_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot n p)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((ans + (Z.quot (Z.quot n p) (p + q))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot n p)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((-9223372036854775808) <= (ans + (Z.quot (Z.quot n p) (p + q)))) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot n p)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ (((Z.quot n p) ≠ (INT_MIN)) ∨ ((p + q) ≠ (-1))) ” &&
  “ ((p + q) ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot n p)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((p + q) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + q)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot m q)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((ans + (Z.quot (Z.quot m q) (p + q))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ans + (Z.quot (Z.quot m q) (p + q)))) ”
) ∨
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot m q)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((ans + (Z.quot (Z.quot m q) (p + q))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ans + (Z.quot (Z.quot m q) (p + q)))) ”
)

noncomputable def solver_safety_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot m q)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((ans + (Z.quot (Z.quot m q) (p + q))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot m q)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((-9223372036854775808) <= (ans + (Z.quot (Z.quot m q) (p + q)))) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot m q)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ (((Z.quot m q) ≠ (INT_MIN)) ∨ ((p + q) ≠ (-1))) ” &&
  “ ((p + q) ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot m q)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((p + q) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + q)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((p * p) < n)) (PreH9 : (1 <= q)) (PreH10 : (q <= 1415)) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH13 : (RCProgress n m p q ans)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((p * p) < n)) (PreH9 : (1 <= q)) (PreH10 : (q <= 1415)) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH13 : (RCProgress n m p q ans)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> ((ans + (Z.quot (Z.quot n p) (p + q)))))
|--
  “ ((q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q + 1)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> ((ans + (Z.quot (Z.quot n p) (p + q)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> ((ans + (Z.quot (Z.quot m q) (p + q)))))
|--
  “ ((q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q + 1)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> ((ans + (Z.quot (Z.quot m q) (p + q)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH15 : (RCProgress n m p q ans)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q + 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH15 : (RCProgress n m p q ans)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 2000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 2000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 1415) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (2000000 * ((1 - 1) * 1415))) ” &&
  “ (RCProgress n m 1 1 (0 : Int)) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)) ,
  TT && emp 
|--
  “ (RCProgress n m 1 1 (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)) ,
  (RCProgress n m 1 1 (0 : Int))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (ans : Int) ,
forall (PreH1 : ((p * p) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((0 : Int) <= ans)) (PreH9 : (ans <= (2000000 * ((p - 1) * 1415)))) (PreH10 : (RCProgress n m p 1 ans)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 2000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 2000000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 1415) ” &&
  “ ((p * p) < n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 1415) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= (2000000 * (((p - 1) * 1415) + (1 - 1)))) ” &&
  “ (RCProgress n m p 1 ans) ”
  &&  emp

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((p * p) < n)) (PreH9 : (1 <= q)) (PreH10 : (q <= 1415)) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH13 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 2000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 2000000) ” &&
  “ (1 <= (p + 1)) ” &&
  “ ((p + 1) <= 1415) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= (2000000 * (((p + 1) - 1) * 1415))) ” &&
  “ (RCProgress n m (p + 1) 1 ans) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((p * p) < n)) (PreH9 : (1 <= q)) (PreH10 : (q <= 1415)) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH13 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (RCProgress n m (p + 1) 1 ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((p * p) < n)) (PreH9 : (1 <= q)) (PreH10 : (q <= 1415)) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH13 : (RCProgress n m p q ans)) ,
  (RCProgress n m (p + 1) 1 ans)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 2000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 2000000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 1415) ” &&
  “ ((p * p) < n) ” &&
  “ (1 <= (q + 1)) ” &&
  “ ((q + 1) <= 1415) ” &&
  “ ((0 : Int) <= (ans + (Z.quot (Z.quot n p) (p + q)))) ” &&
  “ ((ans + (Z.quot (Z.quot n p) (p + q))) <= (2000000 * (((p - 1) * 1415) + ((q + 1) - 1)))) ” &&
  “ (RCProgress n m p (q + 1) (ans + (Z.quot (Z.quot n p) (p + q)))) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (RCProgress n m p (q + 1) (ans + (Z.quot (Z.quot n p) (p + q)))) ” &&
  “ ((ans + (Z.quot (Z.quot n p) (p + q))) <= (2000000 * (((p - 1) * 1415) + ((q + 1) - 1)))) ” &&
  “ ((0 : Int) <= (ans + (Z.quot (Z.quot n p) (p + q)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  (RCProgress n m p (q + 1) (ans + (Z.quot (Z.quot n p) (p + q))))

noncomputable def solver_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((ans + (Z.quot (Z.quot n p) (p + q))) <= (2000000 * (((p - 1) * 1415) + ((q + 1) - 1))))

noncomputable def solver_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((0 : Int) <= (ans + (Z.quot (Z.quot n p) (p + q))))

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 2000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 2000000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 1415) ” &&
  “ ((p * p) < n) ” &&
  “ (1 <= (q + 1)) ” &&
  “ ((q + 1) <= 1415) ” &&
  “ ((0 : Int) <= (ans + (Z.quot (Z.quot m q) (p + q)))) ” &&
  “ ((ans + (Z.quot (Z.quot m q) (p + q))) <= (2000000 * (((p - 1) * 1415) + ((q + 1) - 1)))) ” &&
  “ (RCProgress n m p (q + 1) (ans + (Z.quot (Z.quot m q) (p + q)))) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (RCProgress n m p (q + 1) (ans + (Z.quot (Z.quot m q) (p + q)))) ” &&
  “ ((ans + (Z.quot (Z.quot m q) (p + q))) <= (2000000 * (((p - 1) * 1415) + ((q + 1) - 1)))) ” &&
  “ ((0 : Int) <= (ans + (Z.quot (Z.quot m q) (p + q)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  (RCProgress n m p (q + 1) (ans + (Z.quot (Z.quot m q) (p + q))))

noncomputable def solver_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((ans + (Z.quot (Z.quot m q) (p + q))) <= (2000000 * (((p - 1) * 1415) + ((q + 1) - 1))))

noncomputable def solver_entail_wit_4_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((0 : Int) <= (ans + (Z.quot (Z.quot m q) (p + q))))

noncomputable def solver_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH15 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 2000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 2000000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 1415) ” &&
  “ ((p * p) < n) ” &&
  “ (1 <= (q + 1)) ” &&
  “ ((q + 1) <= 1415) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= (2000000 * (((p - 1) * 1415) + ((q + 1) - 1)))) ” &&
  “ (RCProgress n m p (q + 1) ans) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH15 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (RCProgress n m p (q + 1) ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH15 : (RCProgress n m p q ans)) ,
  (RCProgress n m p (q + 1) ans)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) (p : Int) (ans : Int) ,
forall (PreH1 : ((p * p) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((0 : Int) <= ans)) (PreH9 : (ans <= (2000000 * ((p - 1) * 1415)))) (PreH10 : (RCProgress n m p 1 ans)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_lib.Spec  n m ans) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (p : Int) (ans : Int) ,
forall (PreH1 : ((p * p) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((0 : Int) <= ans)) (PreH9 : (ans <= (2000000 * ((p - 1) * 1415)))) (PreH10 : (RCProgress n m p 1 ans)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_lib.Spec  n m ans) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (ans : Int) ,
forall (PreH1 : ((p * p) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((0 : Int) <= ans)) (PreH9 : (ans <= (2000000 * ((p - 1) * 1415)))) (PreH10 : (RCProgress n m p 1 ans)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_lib.Spec  n m ans)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((p * p) < n)) (PreH9 : (1 <= q)) (PreH10 : (q <= 1415)) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH13 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (1 <= p) ” &&
  “ (p <= 2000000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 2000000) ” &&
  “ ((q * q) < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 2000000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 1415) ” &&
  “ ((p * p) < n) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1415) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= (2000000 * (((p - 1) * 1415) + (q - 1)))) ” &&
  “ (RCProgress n m p q ans) ”
  &&  emp


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_gcd_int_safety_wit_1 : gcd_int_safety_wit_1 (programVariables := programVariables)
  proof_of_gcd_int_entail_wit_1 : gcd_int_entail_wit_1 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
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
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_gcd_int_entail_wit_2 : gcd_int_entail_wit_2 (programVariables := programVariables)
  proof_of_gcd_int_return_wit_1 : gcd_int_return_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_goal
