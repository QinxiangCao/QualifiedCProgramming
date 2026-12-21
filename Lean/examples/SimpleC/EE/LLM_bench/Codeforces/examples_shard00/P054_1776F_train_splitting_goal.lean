import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P054_1776F_train_splitting_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1) <= ((@Zlength (Int × Int)) (e)))) (PreH5 : (((@Zlength (Int × Int)) (e)) <= 1225)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (e)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ (((@Prod.fst Int Int) ((Znth i e __default))) < n)) ∧ (((0 : Int) <= ((@Prod.snd Int Int) ((Znth i e __default)))) ∧ (((@Prod.snd Int Int) ((Znth i e __default))) < n))))) (PreH7 : (Pre n e)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ ((Znth i v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i e __default))))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full retval n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "deg" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full deg n degrees)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
|--
  “ (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full deg n degrees)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full deg n ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full colors m)
|--
  “ (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) ”
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full deg n ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full colors m)
|--
  “ (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full deg n ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full colors m)
|--
  “ (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full deg n ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full colors m)
|--
  “ ((INT_MIN) <= ((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full deg n ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full colors m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full deg n ((@replace_Znth Int) ((Znth i v_data (0 : Int))) (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))))
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full colors m)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full deg n ((@replace_Znth Int) ((Znth i v_data (0 : Int))) (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))))
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full colors m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  ((( &( "pivot" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  ((( &( "pivot" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |-> ((-1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (pivot = (-1))) (PreH4 : (3 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((n - 1) <= m)) (PreH7 : (m <= 1225)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH12 : (Pre n e)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotPrefix n degrees i)) (PreH17 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  (intArray.full deg n degrees)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (pivot = (-1))) (PreH4 : (3 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((n - 1) <= m)) (PreH7 : (m <= 1225)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH12 : (Pre n e)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotPrefix n degrees i)) (PreH17 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  (intArray.full deg n degrees)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i degrees (0 : Int)) >= (n - 1))) (PreH2 : (i < n)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotPrefix n degrees i)) (PreH18 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  (intArray.full deg n degrees)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i degrees (0 : Int)) >= (n - 1))) (PreH2 : (i < n)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotPrefix n degrees i)) (PreH18 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  (intArray.full deg n degrees)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (deg ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1) <= m)) (PreH5 : (m <= 1225)) (PreH6 : (m = ((@Zlength (Int × Int)) (e)))) (PreH7 : (((@Zlength Int) (u_data)) = m)) (PreH8 : (((@Zlength Int) (v_data)) = m)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH10 : (Pre n e)) (PreH11 : (DegreePrefix n e m degrees)) (PreH12 : (PivotChoice n degrees pivot)) ,
  ((( &( "kinds" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot >= (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  ((( &( "kinds" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot >= (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "kinds" ) )) # Int |-> (2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) = pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i u_data (0 : Int)) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (kinds = 2)) (PreH5 : ((0 : Int) <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) = pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full deg n degrees)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) = pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i u_data (0 : Int)) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (kinds = 2)) (PreH5 : ((0 : Int) <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full v m v_data)
  ** (intArray.full deg n degrees)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i u_data (0 : Int)) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (kinds = 2)) (PreH5 : ((0 : Int) <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full v m v_data)
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full deg n degrees)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot < (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  ((( &( "kinds" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot < (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  ((( &( "first" ) )) # Int |->_)
  ** ((( &( "kinds" ) )) # Int |-> (3))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot < (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "first" ) )) # Int |-> (1))
  ** ((( &( "kinds" ) )) # Int |-> (3))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 1)) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = (0 : Int))) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < m)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (kinds = 3)) (PreH5 : (pivot = (-1))) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Int × Int)) (e)))) (PreH11 : (((@Zlength Int) (u_data)) = m)) (PreH12 : (((@Zlength Int) (v_data)) = m)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH14 : (Pre n e)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotChoice n degrees pivot)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= m)) (PreH19 : (first = (0 : Int))) (PreH20 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < m)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (kinds = 3)) (PreH5 : (pivot = (-1))) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Int × Int)) (e)))) (PreH11 : (((@Zlength Int) (u_data)) = m)) (PreH12 : (((@Zlength Int) (v_data)) = m)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH14 : (Pre n e)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotChoice n degrees pivot)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= m)) (PreH19 : (first = 1)) (PreH20 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ False ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ False ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ False ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = (0 : Int))) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ False ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = (0 : Int))) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.full v m v_data)
  ** (intArray.full deg n degrees)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.full v m v_data)
  ** (intArray.full deg n degrees)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.full deg n degrees)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = (0 : Int))) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.full deg n degrees)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full v m v_data)
  ** (intArray.full deg n degrees)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full v m v_data)
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full v m v_data)
  ** (intArray.full deg n degrees)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full v m v_data)
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full deg n degrees)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = (0 : Int))) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full deg n degrees)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = (0 : Int))) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (3 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.full deg n degrees)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (3 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (3 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.full deg n degrees)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (3 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "kinds" ) )) # Int |-> (kinds))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** (intArray.full deg n degrees)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1) <= ((@Zlength (Int × Int)) (e)))) (PreH5 : (((@Zlength (Int × Int)) (e)) <= 1225)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (e)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ (((@Prod.fst Int Int) ((Znth i e __default))) < n)) ∧ (((0 : Int) <= ((@Prod.snd Int Int) ((Znth i e __default)))) ∧ (((@Prod.snd Int Int) ((Znth i e __default))) < n))))) (PreH7 : (Pre n e)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ ((Znth i v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i e __default))))))) ,
  (intArray.full retval n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
|--
  EX degrees : (List Int),
  “ (retval ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (DegreePrefix n e (0 : Int) degrees) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * (0 : Int))))) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full retval n degrees)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1) <= ((@Zlength (Int × Int)) (e)))) (PreH5 : (((@Zlength (Int × Int)) (e)) <= 1225)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (e)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ (((@Prod.fst Int Int) ((Znth i e __default))) < n)) ∧ (((0 : Int) <= ((@Prod.snd Int Int) ((Znth i e __default)))) ∧ (((@Prod.snd Int Int) ((Znth i e __default))) < n))))) (PreH7 : (Pre n e)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ ((Znth i v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i e __default))))))) ,
  TT && emp 
|--
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int))) ∧ ((Znth x ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int)) <= (2 * (0 : Int))))) ” &&
  “ (DegreePrefix n e (0 : Int) ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1) <= ((@Zlength (Int × Int)) (e)))) (PreH5 : (((@Zlength (Int × Int)) (e)) <= 1225)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (e)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ (((@Prod.fst Int Int) ((Znth i e __default))) < n)) ∧ (((0 : Int) <= ((@Prod.snd Int Int) ((Znth i e __default)))) ∧ (((@Prod.snd Int Int) ((Znth i e __default))) < n))))) (PreH7 : (Pre n e)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ ((Znth i v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i e __default))))))) ,
  forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int))) ∧ ((Znth x ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int)) <= (2 * (0 : Int)))))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1) <= ((@Zlength (Int × Int)) (e)))) (PreH5 : (((@Zlength (Int × Int)) (e)) <= 1225)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (e)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ (((@Prod.fst Int Int) ((Znth i e __default))) < n)) ∧ (((0 : Int) <= ((@Prod.snd Int Int) ((Znth i e __default)))) ∧ (((@Prod.snd Int Int) ((Znth i e __default))) < n))))) (PreH7 : (Pre n e)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ ((Znth i v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i e __default))))))) ,
  (DegreePrefix n e (0 : Int) ((@repeat_Z Int) ((0 : Int)) (n)))

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1) <= ((@Zlength (Int × Int)) (e)))) (PreH5 : (((@Zlength (Int × Int)) (e)) <= 1225)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (e)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ (((@Prod.fst Int Int) ((Znth i e __default))) < n)) ∧ (((0 : Int) <= ((@Prod.snd Int Int) ((Znth i e __default)))) ∧ (((@Prod.snd Int Int) ((Znth i e __default))) < n))))) (PreH7 : (Pre n e)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ ((Znth i v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i e __default))))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full deg n ((@replace_Znth Int) ((Znth i v_data (0 : Int))) (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))))
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.undef_full colors m)
|--
  EX degrees_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (DegreePrefix n e (i + 1) degrees_2) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees_2 (0 : Int))) ∧ ((Znth x degrees_2 (0 : Int)) <= (2 * (i + 1))))) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  TT && emp 
|--
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x ((@replace_Znth Int) ((Znth i v_data (0 : Int))) (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))) (0 : Int))) ∧ ((Znth x ((@replace_Znth Int) ((Znth i v_data (0 : Int))) (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))) (0 : Int)) <= (2 * (i + 1))))) ” &&
  “ (DegreePrefix n e (i + 1) ((@replace_Znth Int) ((Znth i v_data (0 : Int))) (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x ((@replace_Znth Int) ((Znth i v_data (0 : Int))) (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))) (0 : Int))) ∧ ((Znth x ((@replace_Znth Int) ((Znth i v_data (0 : Int))) (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))) (0 : Int)) <= (2 * (i + 1)))))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (DegreePrefix n e (i + 1) ((@replace_Znth Int) ((Znth i v_data (0 : Int))) (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ ((-1) = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotPrefix n degrees_2 (0 : Int)) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees_2 (0 : Int))) ∧ ((Znth x degrees_2 (0 : Int)) <= (n - 1)))) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  TT && emp 
|--
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1)))) ” &&
  “ (PivotPrefix n degrees (0 : Int)) ” &&
  “ (DegreePrefix n e m degrees) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (PivotPrefix n degrees (0 : Int))

noncomputable def solver_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (DegreePrefix n e m degrees)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i degrees (0 : Int)) >= (n - 1))) (PreH2 : (i < n)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotPrefix n degrees i)) (PreH18 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  (intArray.full deg n degrees)
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
|--
  EX degrees_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotPrefix n degrees_2 (i + 1)) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees_2 (0 : Int))) ∧ ((Znth x degrees_2 (0 : Int)) <= (n - 1)))) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i degrees (0 : Int)) >= (n - 1))) (PreH2 : (i < n)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotPrefix n degrees i)) (PreH18 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  TT && emp 
|--
  “ (PivotPrefix n degrees (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i degrees (0 : Int)) >= (n - 1))) (PreH2 : (i < n)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotPrefix n degrees i)) (PreH18 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  (PivotPrefix n degrees (i + 1))

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (pivot = (-1))) (PreH4 : (3 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((n - 1) <= m)) (PreH7 : (m <= 1225)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH12 : (Pre n e)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotPrefix n degrees i)) (PreH17 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (pivot = (-1))) (PreH4 : (3 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((n - 1) <= m)) (PreH7 : (m <= 1225)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH12 : (Pre n e)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotPrefix n degrees i)) (PreH17 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  TT && emp 
|--
  “ (PivotChoice n degrees (-1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (pivot = (-1))) (PreH4 : (3 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((n - 1) <= m)) (PreH7 : (m <= 1225)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH12 : (Pre n e)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotPrefix n degrees i)) (PreH17 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  (PivotChoice n degrees (-1))

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i degrees (0 : Int)) < (n - 1))) (PreH2 : (i < n)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotPrefix n degrees i)) (PreH18 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  (intArray.full deg n degrees)
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
|--
  EX degrees_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 i) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i degrees (0 : Int)) < (n - 1))) (PreH2 : (i < n)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotPrefix n degrees i)) (PreH18 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  TT && emp 
|--
  “ (PivotChoice n degrees i) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i degrees (0 : Int)) < (n - 1))) (PreH2 : (i < n)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotPrefix n degrees i)) (PreH18 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  (PivotChoice n degrees i)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot >= (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (2 = 2) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (PivotColorPrefix e pivot (0 : Int) labels) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) (0 : Int) labels)
  ** (intArray.undef_seg colors (0 : Int) m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot >= (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  TT && emp 
|--
  “ (PivotColorPrefix e pivot (0 : Int) (@List.nil Int)) ” &&
  “ (pivot < n) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot >= (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  (PivotColorPrefix e pivot (0 : Int) (@List.nil Int))

noncomputable def solver_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot >= (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  (pivot < n)

noncomputable def solver_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) = pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 2) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (PivotColorPrefix e pivot (i + 1) labels_2) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) = pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  TT && emp 
|--
  “ (PivotColorPrefix e pivot (i + 1) (labels ++ (1 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) = pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  (PivotColorPrefix e pivot (i + 1) (labels ++ (1 :: (@List.nil Int))))

noncomputable def solver_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i u_data (0 : Int)) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (kinds = 2)) (PreH5 : ((0 : Int) <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 2) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (PivotColorPrefix e pivot (i + 1) labels_2) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i u_data (0 : Int)) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (kinds = 2)) (PreH5 : ((0 : Int) <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels)) ,
  TT && emp 
|--
  “ (PivotColorPrefix e pivot (i + 1) (labels ++ (1 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i u_data (0 : Int)) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (kinds = 2)) (PreH5 : ((0 : Int) <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels)) ,
  (PivotColorPrefix e pivot (i + 1) (labels ++ (1 :: (@List.nil Int))))

noncomputable def solver_entail_wit_7_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 2) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (PivotColorPrefix e pivot (i + 1) labels_2) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  TT && emp 
|--
  “ (PivotColorPrefix e pivot (i + 1) (labels ++ (2 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  (PivotColorPrefix e pivot (i + 1) (labels ++ (2 :: (@List.nil Int))))

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot < (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (1 = 1) ” &&
  “ (CompleteColorPrefix e (0 : Int) 1 labels) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) (0 : Int) labels)
  ** (intArray.undef_seg colors (0 : Int) m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot < (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  TT && emp 
|--
  “ (CompleteColorPrefix e (0 : Int) 1 (@List.nil Int)) ” &&
  “ (pivot = (-1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot < (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  (CompleteColorPrefix e (0 : Int) 1 (@List.nil Int))

noncomputable def solver_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot < (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  (pivot = (-1))

noncomputable def solver_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (CompleteColorPrefix e (i + 1) (0 : Int) labels_2) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (2 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (2 :: (@List.nil Int))))

noncomputable def solver_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (CompleteColorPrefix e (i + 1) (0 : Int) labels_2) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (1 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (1 :: (@List.nil Int))))

noncomputable def solver_entail_wit_9_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (CompleteColorPrefix e (i + 1) (0 : Int) labels_2) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (1 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (1 :: (@List.nil Int))))

noncomputable def solver_entail_wit_9_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = (0 : Int))) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (CompleteColorPrefix e (i + 1) (0 : Int) labels_2) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = (0 : Int))) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (2 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = (0 : Int))) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (2 :: (@List.nil Int))))

noncomputable def solver_entail_wit_9_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (3 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (first = 1) ” &&
  “ (CompleteColorPrefix e (i + 1) first labels_2) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1) 1 (labels ++ (3 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (CompleteColorPrefix e (i + 1) 1 (labels ++ (3 :: (@List.nil Int))))

noncomputable def solver_entail_wit_9_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.seg colors (0 : Int) (i + 1) (labels ++ (3 :: (@List.nil Int))))
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (first = (0 : Int)) ” &&
  “ (CompleteColorPrefix e (i + 1) first labels_2) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (3 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (3 :: (@List.nil Int))))

noncomputable def solver_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 2)) (PreH4 : ((0 : Int) <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Int × Int)) (e)))) (PreH11 : (((@Zlength Int) (u_data)) = m)) (PreH12 : (((@Zlength Int) (v_data)) = m)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH14 : (Pre n e)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotChoice n degrees pivot)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= m)) (PreH19 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX result : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (kinds = 2) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ (Pre n e) ” &&
  “ (((@Zlength Int) (result)) = m) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) (result))) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.full colors m result)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 2)) (PreH4 : ((0 : Int) <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Int × Int)) (e)))) (PreH11 : (((@Zlength Int) (u_data)) = m)) (PreH12 : (((@Zlength Int) (v_data)) = m)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH14 : (Pre n e)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotChoice n degrees pivot)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= m)) (PreH19 : (PivotColorPrefix e pivot i labels)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (2) (labels))) ” &&
  “ (((@Zlength Int) (labels)) = m) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 2)) (PreH4 : ((0 : Int) <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Int × Int)) (e)))) (PreH11 : (((@Zlength Int) (u_data)) = m)) (PreH12 : (((@Zlength Int) (v_data)) = m)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH14 : (Pre n e)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotChoice n degrees pivot)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= m)) (PreH19 : (PivotColorPrefix e pivot i labels)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (2) (labels)))

noncomputable def solver_entail_wit_10_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 2)) (PreH4 : ((0 : Int) <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Int × Int)) (e)))) (PreH11 : (((@Zlength Int) (u_data)) = m)) (PreH12 : (((@Zlength Int) (v_data)) = m)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH14 : (Pre n e)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotChoice n degrees pivot)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= m)) (PreH19 : (PivotColorPrefix e pivot i labels)) ,
  (((@Zlength Int) (labels)) = m)

noncomputable def solver_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 1)) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX result : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ (pivot = (-1)) ” &&
  “ (kinds = 3) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ (Pre n e) ” &&
  “ (((@Zlength Int) (result)) = m) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) (result))) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.full colors m result)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 1)) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (3) (labels))) ” &&
  “ (((@Zlength Int) (labels)) = m) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 1)) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (3) (labels)))

noncomputable def solver_entail_wit_10_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 1)) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  (((@Zlength Int) (labels)) = m)

noncomputable def solver_entail_wit_10_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = (0 : Int))) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX result : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ (pivot = (-1)) ” &&
  “ (kinds = 3) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ (Pre n e) ” &&
  “ (((@Zlength Int) (result)) = m) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) (result))) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.full colors m result)
  ** (intArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = (0 : Int))) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (3) (labels))) ” &&
  “ (((@Zlength Int) (labels)) = m) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = (0 : Int))) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (3) (labels)))

noncomputable def solver_entail_wit_10_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = (0 : Int))) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  (((@Zlength Int) (labels)) = m)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (result : (List Int)) (deg : Int) (pivot : Int) (kinds : Int) ,
forall (PreH1 : (deg ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (kinds = 2)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : (Pre n e)) (PreH11 : (((@Zlength Int) (result)) = m)) (PreH12 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) (result)))) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.full colors m result)
|--
  EX color_count : Int, EX result_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (color_count) (result_2))) ” &&
  “ (kinds = color_count) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.full colors m result_2)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (result : (List Int)) (deg : Int) (pivot : Int) (kinds : Int) ,
forall (PreH1 : (deg ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : (pivot = (-1))) (PreH5 : (kinds = 3)) (PreH6 : (m = ((@Zlength (Int × Int)) (e)))) (PreH7 : (((@Zlength Int) (u_data)) = m)) (PreH8 : (((@Zlength Int) (v_data)) = m)) (PreH9 : (Pre n e)) (PreH10 : (((@Zlength Int) (result)) = m)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) (result)))) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.full colors m result)
|--
  EX color_count : Int, EX result_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (color_count) (result_2))) ” &&
  “ (kinds = color_count) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.full colors m result_2)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (3 <= n)) (PreH2 : (n <= 50)) (PreH3 : ((n - 1) <= ((@Zlength (Int × Int)) (e)))) (PreH4 : (((@Zlength (Int × Int)) (e)) <= 1225)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (e)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ (((@Prod.fst Int Int) ((Znth i e __default))) < n)) ∧ (((0 : Int) <= ((@Prod.snd Int Int) ((Znth i e __default)))) ∧ (((@Prod.snd Int Int) ((Znth i e __default))) < n))))) (PreH6 : (Pre n e)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ ((Znth i v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i e __default))))))) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n = n) ” &&
  “ (sizeof(INT) = sizeof(INT)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength (Int × Int)) (e)) <= 1225) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (e)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ (((@Prod.fst Int Int) ((Znth i e __default))) < n)) ∧ (((0 : Int) <= ((@Prod.snd Int Int) ((Znth i e __default)))) ∧ (((@Prod.snd Int Int) ((Znth i e __default))) < n)))) ” &&
  “ (Pre n e) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ ((Znth i v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i e __default)))))) ”
  &&  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (DegreePrefix n e i degrees) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i)))) ”
  &&  (((u + (i * sizeof(INT)))) # Int |-> ((Znth i u_data (0 : Int))))
  ** (intArray.missing_i u i (0 : Int) m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (DegreePrefix n e i degrees) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i)))) ”
  &&  (((deg + ((Znth i u_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i u_data (0 : Int)) degrees (0 : Int))))
  ** (intArray.missing_i deg (Znth i u_data (0 : Int)) (0 : Int) n degrees)
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full deg n degrees)
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
|--
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (DegreePrefix n e i degrees) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i)))) ”
  &&  (((deg + ((Znth i u_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i deg (Znth i u_data (0 : Int)) (0 : Int) n degrees)
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full deg n ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
|--
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (DegreePrefix n e i degrees) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i)))) ”
  &&  (((v + (i * sizeof(INT)))) # Int |-> ((Znth i v_data (0 : Int))))
  ** (intArray.missing_i v i (0 : Int) m v_data)
  ** (intArray.full deg n ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))
  ** (intArray.full u m u_data)
  ** (intArray.undef_full colors m)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full v m v_data)
  ** (intArray.full deg n ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))
  ** (intArray.full u m u_data)
  ** (intArray.undef_full colors m)
|--
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (DegreePrefix n e i degrees) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i)))) ”
  &&  (((deg + ((Znth i v_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int))))
  ** (intArray.missing_i deg (Znth i v_data (0 : Int)) (0 : Int) n ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.undef_full colors m)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (intArray.full deg n ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.undef_full colors m)
|--
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (DegreePrefix n e i degrees) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i)))) ”
  &&  (((deg + ((Znth i v_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i deg (Znth i v_data (0 : Int)) (0 : Int) n ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.undef_full colors m)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (pivot = (-1))) (PreH4 : (3 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((n - 1) <= m)) (PreH7 : (m <= 1225)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH12 : (Pre n e)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotPrefix n degrees i)) (PreH17 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)
  ** (intArray.full deg n degrees)
|--
  “ (i < n) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotPrefix n degrees i) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1)))) ”
  &&  (((deg + (i * sizeof(INT)))) # Int |-> ((Znth i degrees (0 : Int))))
  ** (intArray.missing_i deg i (0 : Int) n degrees)
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.undef_full colors m)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 2)) (PreH4 : ((0 : Int) <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Int × Int)) (e)))) (PreH11 : (((@Zlength Int) (u_data)) = m)) (PreH12 : (((@Zlength Int) (v_data)) = m)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH14 : (Pre n e)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotChoice n degrees pivot)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= m)) (PreH19 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 2) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (PivotColorPrefix e pivot i labels) ”
  &&  (((u + (i * sizeof(INT)))) # Int |-> ((Znth i u_data (0 : Int))))
  ** (intArray.missing_i u i (0 : Int) m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH2 : (i < m)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (kinds = 2)) (PreH5 : ((0 : Int) <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ ((Znth i u_data (0 : Int)) ≠ pivot) ” &&
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 2) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (PivotColorPrefix e pivot i labels) ”
  &&  (((v + (i * sizeof(INT)))) # Int |-> ((Znth i v_data (0 : Int))))
  ** (intArray.missing_i v i (0 : Int) m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) = pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ ((Znth i v_data (0 : Int)) = pivot) ” &&
  “ ((Znth i u_data (0 : Int)) ≠ pivot) ” &&
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 2) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (PivotColorPrefix e pivot i labels) ”
  &&  (((colors + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i u_data (0 : Int)) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (kinds = 2)) (PreH5 : ((0 : Int) <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ ((Znth i u_data (0 : Int)) = pivot) ” &&
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 2) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (PivotColorPrefix e pivot i labels) ”
  &&  (((colors + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ ((Znth i v_data (0 : Int)) ≠ pivot) ” &&
  “ ((Znth i u_data (0 : Int)) ≠ pivot) ” &&
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 2) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (PivotColorPrefix e pivot i labels) ”
  &&  (((colors + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 1)) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (first = 1) ” &&
  “ (CompleteColorPrefix e i first labels) ”
  &&  (((u + (i * sizeof(INT)))) # Int |-> ((Znth i u_data (0 : Int))))
  ** (intArray.missing_i u i (0 : Int) m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = (0 : Int))) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (first = (0 : Int)) ” &&
  “ (CompleteColorPrefix e i first labels) ”
  &&  (((u + (i * sizeof(INT)))) # Int |-> ((Znth i u_data (0 : Int))))
  ** (intArray.missing_i u i (0 : Int) m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < m)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (kinds = 3)) (PreH5 : (pivot = (-1))) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Int × Int)) (e)))) (PreH11 : (((@Zlength Int) (u_data)) = m)) (PreH12 : (((@Zlength Int) (v_data)) = m)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH14 : (Pre n e)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotChoice n degrees pivot)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= m)) (PreH19 : (first = (0 : Int))) (PreH20 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ ((Znth i u_data (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (first = (0 : Int)) ” &&
  “ (CompleteColorPrefix e i first labels) ”
  &&  (((v + (i * sizeof(INT)))) # Int |-> ((Znth i v_data (0 : Int))))
  ** (intArray.missing_i v i (0 : Int) m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < m)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (kinds = 3)) (PreH5 : (pivot = (-1))) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Int × Int)) (e)))) (PreH11 : (((@Zlength Int) (u_data)) = m)) (PreH12 : (((@Zlength Int) (v_data)) = m)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH14 : (Pre n e)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotChoice n degrees pivot)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= m)) (PreH19 : (first = 1)) (PreH20 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ ((Znth i u_data (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (first = 1) ” &&
  “ (CompleteColorPrefix e i first labels) ”
  &&  (((v + (i * sizeof(INT)))) # Int |-> ((Znth i v_data (0 : Int))))
  ** (intArray.missing_i v i (0 : Int) m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (first = (0 : Int)) ” &&
  “ ((Znth i u_data (0 : Int)) = (0 : Int)) ” &&
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (first = (0 : Int)) ” &&
  “ (CompleteColorPrefix e i first labels) ”
  &&  (((colors + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (first ≠ (0 : Int)) ” &&
  “ ((Znth i u_data (0 : Int)) = (0 : Int)) ” &&
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (first = 1) ” &&
  “ (CompleteColorPrefix e i first labels) ”
  &&  (((colors + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (first ≠ (0 : Int)) ” &&
  “ ((Znth i v_data (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth i u_data (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (first = 1) ” &&
  “ (CompleteColorPrefix e i first labels) ”
  &&  (((colors + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = (0 : Int))) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ (first = (0 : Int)) ” &&
  “ ((Znth i v_data (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth i u_data (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (first = (0 : Int)) ” &&
  “ (CompleteColorPrefix e i first labels) ”
  &&  (((colors + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ ((Znth i v_data (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth i u_data (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (first = 1) ” &&
  “ (CompleteColorPrefix e i first labels) ”
  &&  (((colors + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.undef_seg colors i m)
  ** (intArray.full deg n degrees)
|--
  “ ((Znth i v_data (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth i u_data (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < m) ” &&
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees) ” &&
  “ (PivotChoice n degrees pivot) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (first = (0 : Int)) ” &&
  “ (CompleteColorPrefix e i first labels) ”
  &&  (((colors + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg colors (i + 1) m)
  ** (intArray.full v m v_data)
  ** (intArray.full u m u_data)
  ** (intArray.seg colors (0 : Int) i labels)
  ** (intArray.full deg n degrees)

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (result : (List Int)) (deg : Int) (pivot : Int) (kinds : Int) ,
forall (PreH1 : (deg ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (kinds = 2)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : (Pre n e)) (PreH11 : (((@Zlength Int) (result)) = m)) (PreH12 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) (result)))) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.full colors m result)
  ** (intArray.full deg n degrees)
|--
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (kinds = 2) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ (Pre n e) ” &&
  “ (((@Zlength Int) (result)) = m) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) (result))) ”
  &&  (intArray.full deg n degrees)
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.full colors m result)

noncomputable def solver_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (result : (List Int)) (deg : Int) (pivot : Int) (kinds : Int) ,
forall (PreH1 : (deg ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : (pivot = (-1))) (PreH5 : (kinds = 3)) (PreH6 : (m = ((@Zlength (Int × Int)) (e)))) (PreH7 : (((@Zlength Int) (u_data)) = m)) (PreH8 : (((@Zlength Int) (v_data)) = m)) (PreH9 : (Pre n e)) (PreH10 : (((@Zlength Int) (result)) = m)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) (result)))) ,
  (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.full colors m result)
  ** (intArray.full deg n degrees)
|--
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ (pivot = (-1)) ” &&
  “ (kinds = 3) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ (Pre n e) ” &&
  “ (((@Zlength Int) (result)) = m) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) (result))) ”
  &&  (intArray.full deg n degrees)
  ** (intArray.full u m u_data)
  ** (intArray.full v m v_data)
  ** (intArray.full colors m result)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_46 : solver_safety_wit_46 (programVariables := programVariables)
  proof_of_solver_safety_wit_47 : solver_safety_wit_47 (programVariables := programVariables)
  proof_of_solver_safety_wit_48 : solver_safety_wit_48 (programVariables := programVariables)
  proof_of_solver_safety_wit_49 : solver_safety_wit_49 (programVariables := programVariables)
  proof_of_solver_safety_wit_50 : solver_safety_wit_50 (programVariables := programVariables)
  proof_of_solver_safety_wit_51 : solver_safety_wit_51 (programVariables := programVariables)
  proof_of_solver_safety_wit_52 : solver_safety_wit_52 (programVariables := programVariables)
  proof_of_solver_safety_wit_53 : solver_safety_wit_53 (programVariables := programVariables)
  proof_of_solver_safety_wit_54 : solver_safety_wit_54 (programVariables := programVariables)
  proof_of_solver_safety_wit_55 : solver_safety_wit_55 (programVariables := programVariables)
  proof_of_solver_safety_wit_56 : solver_safety_wit_56 (programVariables := programVariables)
  proof_of_solver_safety_wit_57 : solver_safety_wit_57 (programVariables := programVariables)
  proof_of_solver_safety_wit_58 : solver_safety_wit_58 (programVariables := programVariables)
  proof_of_solver_safety_wit_59 : solver_safety_wit_59 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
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
  proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_3 : solver_entail_wit_7_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_3 : solver_entail_wit_9_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_4 : solver_entail_wit_9_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_5 : solver_entail_wit_9_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_6 : solver_entail_wit_9_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal
