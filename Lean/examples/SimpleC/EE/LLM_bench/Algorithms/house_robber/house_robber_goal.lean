import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program
import SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program
open SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance house_robber_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def rob_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "prev2" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full nums n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def rob_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "prev1" ) )) # Int |->_)
  ** ((( &( "prev2" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full nums n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def rob_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "prev1" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "prev2" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full nums n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def rob_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "take" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> (prev1))
  ** ((( &( "prev2" ) )) # Int |-> (prev2))
|--
  “ ((prev2 + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (prev2 + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "take" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> (prev1))
  ** ((( &( "prev2" ) )) # Int |-> (prev2))
|--
  “ ((prev2 + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (prev2 + (Znth i l (0 : Int)))) ”
)

noncomputable def rob_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "take" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> (prev1))
  ** ((( &( "prev2" ) )) # Int |-> (prev2))
|--
  “ ((prev2 + (Znth i l (0 : Int))) <= INT_MAX) ”

noncomputable def rob_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "take" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> (prev1))
  ** ((( &( "prev2" ) )) # Int |-> (prev2))
|--
  “ ((INT_MIN) <= (prev2 + (Znth i l (0 : Int)))) ”

noncomputable def rob_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> ((prev2 + (Znth i l (0 : Int)))))
  ** ((( &( "prev2" ) )) # Int |-> (prev1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def rob_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> ((prev2 + (Znth i l (0 : Int)))))
  ** ((( &( "prev2" ) )) # Int |-> (prev1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def rob_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> (prev1))
  ** ((( &( "prev2" ) )) # Int |-> (prev1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def rob_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> (prev1))
  ** ((( &( "prev2" ) )) # Int |-> (prev1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def rob_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums n l)
|--
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (HouseRobberDPState l (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (intArray.full nums n l)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (HouseRobberDPState l (0 : Int) (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def rob_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (HouseRobberDPState l (0 : Int) (0 : Int) (0 : Int))

noncomputable def rob_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
|--
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (HouseRobberDPState l (i + 1) prev1 (prev2 + (Znth i l (0 : Int)))) ”
  &&  (intArray.full nums n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  TT && emp 
|--
  “ (HouseRobberDPState l (i + 1) prev1 (prev2 + (Znth i l (0 : Int)))) ”
  &&  emp
)

noncomputable def rob_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (HouseRobberDPState l (i + 1) prev1 (prev2 + (Znth i l (0 : Int))))

noncomputable def rob_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
|--
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (HouseRobberDPState l (i + 1) prev1 prev1) ”
  &&  (intArray.full nums n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  TT && emp 
|--
  “ (HouseRobberDPState l (i + 1) prev1 prev1) ”
  &&  emp
)

noncomputable def rob_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (HouseRobberDPState l (i + 1) prev1 prev1)

noncomputable def rob_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
|--
  “ (HouseRobberAnswer l prev1) ”
  &&  (intArray.full nums n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  TT && emp 
|--
  “ (HouseRobberAnswer l prev1) ”
  &&  emp
)

noncomputable def rob_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  (HouseRobberAnswer l prev1)

noncomputable def rob_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
|--
  “ (i < n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (HouseRobberDPState l i prev2 prev1) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) n l)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_rob_safety_wit_1 : rob_safety_wit_1 (programVariables := programVariables)
  proof_of_rob_safety_wit_2 : rob_safety_wit_2 (programVariables := programVariables)
  proof_of_rob_safety_wit_3 : rob_safety_wit_3 (programVariables := programVariables)
  proof_of_rob_safety_wit_5 : rob_safety_wit_5 (programVariables := programVariables)
  proof_of_rob_safety_wit_6 : rob_safety_wit_6 (programVariables := programVariables)
  proof_of_rob_safety_wit_7 : rob_safety_wit_7 (programVariables := programVariables)
  proof_of_rob_safety_wit_8 : rob_safety_wit_8 (programVariables := programVariables)
  proof_of_rob_partial_solve_wit_1 : rob_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_rob_safety_wit_4 : rob_safety_wit_4 (programVariables := programVariables)
  proof_of_rob_entail_wit_1 : rob_entail_wit_1 (programVariables := programVariables)
  proof_of_rob_entail_wit_2_1 : rob_entail_wit_2_1 (programVariables := programVariables)
  proof_of_rob_entail_wit_2_2 : rob_entail_wit_2_2 (programVariables := programVariables)
  proof_of_rob_return_wit_1 : rob_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_goal
