import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P087_1513F_swapping_problem_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def overlap_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) ,
forall (PreH1 : (na = (0 : Int))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) <= na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) <= nb)) (PreH7 : (nb <= 200000)) (PreH8 : (SegmentsBounded left)) (PreH9 : (SegmentsBounded right)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** (SegArray.full a na left)
  ** (SegArray.full b nb right)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def overlap_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) ,
forall (PreH1 : (nb = (0 : Int))) (PreH2 : (na ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) <= na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left)) (PreH10 : (SegmentsBounded right)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** (SegArray.full a na left)
  ** (SegArray.full b nb right)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def overlap_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH3 : (Permutation right sorted)) (PreH4 : (SegmentsBounded sorted)) (PreH5 : (SegmentsSortedByLeft sorted)) (PreH6 : (nb ≠ (0 : Int))) (PreH7 : (na ≠ (0 : Int))) (PreH8 : (na = ((@Zlength (Int × Int)) (left)))) (PreH9 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH10 : ((0 : Int) <= na)) (PreH11 : (na <= 200000)) (PreH12 : ((0 : Int) <= nb)) (PreH13 : (nb <= 200000)) (PreH14 : (SegmentsBounded left)) (PreH15 : (SegmentsBounded right)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full retval nb)
  ** ((( &( "pref" ) )) # Ptr |-> (retval))
  ** (SegArray.full b nb sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** (SegArray.full a na left)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def overlap_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (i - 1) «prefix» (0 : Int)) > ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Int) («prefix»)) = i)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left)) (PreH14 : (Permutation right sorted)) (PreH15 : (SegmentsBounded sorted)) (PreH16 : (SegmentsSortedByLeft sorted)) (PreH17 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (((pref + (i * sizeof(INT)))) # Int |-> ((Znth (i - 1) «prefix» (0 : Int))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def overlap_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (i - 1) «prefix» (0 : Int)) > ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Int) («prefix»)) = i)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left)) (PreH14 : (Permutation right sorted)) (PreH15 : (SegmentsBounded sorted)) (PreH16 : (SegmentsSortedByLeft sorted)) (PreH17 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (((pref + (i * sizeof(INT)))) # Int |-> ((Znth (i - 1) «prefix» (0 : Int))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def overlap_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i = (0 : Int))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref i «prefix»)
  ** (((pref + (i * sizeof(INT)))) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def overlap_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i = (0 : Int))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref i «prefix»)
  ** (((pref + (i * sizeof(INT)))) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def overlap_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (i - 1) «prefix» (0 : Int)) <= ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Int) («prefix»)) = i)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left)) (PreH14 : (Permutation right sorted)) (PreH15 : (SegmentsBounded sorted)) (PreH16 : (SegmentsSortedByLeft sorted)) (PreH17 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (((pref + (i * sizeof(INT)))) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def overlap_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (i - 1) «prefix» (0 : Int)) <= ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Int) («prefix»)) = i)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left)) (PreH14 : (Permutation right sorted)) (PreH15 : (SegmentsBounded sorted)) (PreH16 : (SegmentsSortedByLeft sorted)) (PreH17 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (((pref + (i * sizeof(INT)))) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def overlap_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (i - 1) «prefix» (0 : Int)) > ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Int) («prefix»)) = i)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left)) (PreH14 : (Permutation right sorted)) (PreH15 : (SegmentsBounded sorted)) (PreH16 : (SegmentsSortedByLeft sorted)) (PreH17 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (((pref + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def overlap_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref i «prefix»)
  ** (((pref + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def overlap_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref i «prefix»)
  ** (((pref + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def overlap_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (i - 1) «prefix» (0 : Int)) > ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Int) («prefix»)) = i)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left)) (PreH14 : (Permutation right sorted)) (PreH15 : (SegmentsBounded sorted)) (PreH16 : (SegmentsSortedByLeft sorted)) (PreH17 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (((pref + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def overlap_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (PreH1 : (i >= nb)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  ((( &( "best" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref i «prefix»)
  ** (intArray.undef_full (pref + (i * sizeof(INT))) (nb - i))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def overlap_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (PreH1 : (i >= nb)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref i «prefix»)
  ** (intArray.undef_full (pref + (i * sizeof(INT))) (nb - i))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def overlap_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (best : Int) (pref : Int) ,
forall (PreH1 : (i < na)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= na)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (((@Zlength Int) («prefix»)) = nb)) (PreH14 : (SegmentsBounded left)) (PreH15 : (Permutation right sorted)) (PreH16 : (SegmentsBounded sorted)) (PreH17 : (SegmentsSortedByLeft sorted)) (PreH18 : (PrefixRightMaxima sorted «prefix» nb)) (PreH19 : (DirectedOverlapMaximumPrefix left right i best)) ,
  ((( &( "lo" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref nb «prefix»)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def overlap_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  ((( &( "md" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref nb «prefix»)
|--
  “ (((lo + hi) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def overlap_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  ((( &( "md" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref nb «prefix»)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”

noncomputable def overlap_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  ((( &( "md" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref nb «prefix»)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def overlap_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (md : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.fst Int Int) ((Znth md sorted __default))) <= ((@Prod.fst Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= md)) (PreH12 : (md < hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "md" ) )) # Int |-> (md))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b md ((@sublist (Int × Int)) ((0 : Int)) (md) (sorted)))
  ** ((&((((b + (md * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth md sorted __default)))))
  ** ((&((((b + (md * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth md sorted __default)))))
  ** (SegArray.full (b + ((md + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - md) - 1) ((@sublist (Int × Int)) ((md + 1)) (nb) (sorted)))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref nb «prefix»)
|--
  “ ((md + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (md + 1)) ”

noncomputable def overlap_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (md : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.fst Int Int) ((Znth md sorted __default))) <= ((@Prod.fst Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= md)) (PreH12 : (md < hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "md" ) )) # Int |-> (md))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b md ((@sublist (Int × Int)) ((0 : Int)) (md) (sorted)))
  ** ((&((((b + (md * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth md sorted __default)))))
  ** ((&((((b + (md * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth md sorted __default)))))
  ** (SegArray.full (b + ((md + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - md) - 1) ((@sublist (Int × Int)) ((md + 1)) (nb) (sorted)))
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref nb «prefix»)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def overlap_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "x" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((lo - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo - 1)) ”

noncomputable def overlap_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (na = ((@Zlength (Int × Int)) (left)))) (PreH2 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH3 : ((0 : Int) < na)) (PreH4 : (na <= 200000)) (PreH5 : ((0 : Int) < nb)) (PreH6 : (nb <= 200000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < na)) (PreH9 : ((0 : Int) <= lo)) (PreH10 : (lo = hi)) (PreH11 : (hi <= nb)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 1000000000)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH15 : (((@Zlength Int) («prefix»)) = nb)) (PreH16 : (SegmentsBounded left)) (PreH17 : (Permutation right sorted)) (PreH18 : (SegmentsBounded sorted)) (PreH19 : (SegmentsSortedByLeft sorted)) (PreH20 : (PrefixRightMaxima sorted «prefix» nb)) (PreH21 : (DirectedOverlapMaximumPrefix left right i best)) (PreH22 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH23 : (lo ≠ (0 : Int))) ,
  ((( &( "x" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref nb «prefix»)
|--
  “ ((lo - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo - 1)) ”

noncomputable def overlap_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (na = ((@Zlength (Int × Int)) (left)))) (PreH2 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH3 : ((0 : Int) < na)) (PreH4 : (na <= 200000)) (PreH5 : ((0 : Int) < nb)) (PreH6 : (nb <= 200000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < na)) (PreH9 : ((0 : Int) <= lo)) (PreH10 : (lo = hi)) (PreH11 : (hi <= nb)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 1000000000)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH15 : (((@Zlength Int) («prefix»)) = nb)) (PreH16 : (SegmentsBounded left)) (PreH17 : (Permutation right sorted)) (PreH18 : (SegmentsBounded sorted)) (PreH19 : (SegmentsSortedByLeft sorted)) (PreH20 : (PrefixRightMaxima sorted «prefix» nb)) (PreH21 : (DirectedOverlapMaximumPrefix left right i best)) (PreH22 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH23 : (lo ≠ (0 : Int))) ,
  ((( &( "x" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref nb «prefix»)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def overlap_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "x" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def overlap_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "x" ) )) # Int |-> ((Znth (lo - 1) «prefix» (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "x" ) )) # Int |-> ((Znth (lo - 1) «prefix» (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
)

noncomputable def overlap_safety_wit_26_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "x" ) )) # Int |-> ((Znth (lo - 1) «prefix» (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= INT_MAX) ”

noncomputable def overlap_safety_wit_26_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "x" ) )) # Int |-> ((Znth (lo - 1) «prefix» (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((INT_MIN) <= ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”

noncomputable def overlap_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "x" ) )) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "x" ) )) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
)

noncomputable def overlap_safety_wit_27_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "x" ) )) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= INT_MAX) ”

noncomputable def overlap_safety_wit_27_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "x" ) )) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((INT_MIN) <= (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”

noncomputable def overlap_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) > best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def overlap_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) > best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def overlap_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) > best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def overlap_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) > best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def overlap_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def overlap_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def overlap_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def overlap_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def overlap_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (na = ((@Zlength (Int × Int)) (left)))) (PreH2 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH3 : ((0 : Int) < na)) (PreH4 : (na <= 200000)) (PreH5 : ((0 : Int) < nb)) (PreH6 : (nb <= 200000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < na)) (PreH9 : ((0 : Int) <= lo)) (PreH10 : (lo = hi)) (PreH11 : (hi <= nb)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 1000000000)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH15 : (((@Zlength Int) («prefix»)) = nb)) (PreH16 : (SegmentsBounded left)) (PreH17 : (Permutation right sorted)) (PreH18 : (SegmentsBounded sorted)) (PreH19 : (SegmentsSortedByLeft sorted)) (PreH20 : (PrefixRightMaxima sorted «prefix» nb)) (PreH21 : (DirectedOverlapMaximumPrefix left right i best)) (PreH22 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH23 : (lo = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref nb «prefix»)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def overlap_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (na = ((@Zlength (Int × Int)) (left)))) (PreH2 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH3 : ((0 : Int) < na)) (PreH4 : (na <= 200000)) (PreH5 : ((0 : Int) < nb)) (PreH6 : (nb <= 200000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < na)) (PreH9 : ((0 : Int) <= lo)) (PreH10 : (lo = hi)) (PreH11 : (hi <= nb)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 1000000000)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH15 : (((@Zlength Int) («prefix»)) = nb)) (PreH16 : (SegmentsBounded left)) (PreH17 : (Permutation right sorted)) (PreH18 : (SegmentsBounded sorted)) (PreH19 : (SegmentsSortedByLeft sorted)) (PreH20 : (PrefixRightMaxima sorted «prefix» nb)) (PreH21 : (DirectedOverlapMaximumPrefix left right i best)) (PreH22 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH23 : (lo = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
  ** (intArray.full pref nb «prefix»)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def overlap_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH3 : (Permutation right sorted)) (PreH4 : (SegmentsBounded sorted)) (PreH5 : (SegmentsSortedByLeft sorted)) (PreH6 : (nb ≠ (0 : Int))) (PreH7 : (na ≠ (0 : Int))) (PreH8 : (na = ((@Zlength (Int × Int)) (left)))) (PreH9 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH10 : ((0 : Int) <= na)) (PreH11 : (na <= 200000)) (PreH12 : ((0 : Int) <= nb)) (PreH13 : (nb <= 200000)) (PreH14 : (SegmentsBounded left)) (PreH15 : (SegmentsBounded right)) ,
  (intArray.undef_full retval nb)
  ** (SegArray.full b nb sorted)
  ** (SegArray.full a na left)
|--
  EX sorted_2 : (List (Int × Int)), EX «prefix» : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nb) ” &&
  “ (((@Zlength Int) («prefix»)) = (0 : Int)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» (0 : Int)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full retval (0 : Int) «prefix»)
  ** (intArray.undef_full (retval + ((0 : Int) * sizeof(INT))) (nb - (0 : Int)))
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH3 : (Permutation right sorted)) (PreH4 : (SegmentsBounded sorted)) (PreH5 : (SegmentsSortedByLeft sorted)) (PreH6 : (nb ≠ (0 : Int))) (PreH7 : (na ≠ (0 : Int))) (PreH8 : (na = ((@Zlength (Int × Int)) (left)))) (PreH9 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH10 : ((0 : Int) <= na)) (PreH11 : (na <= 200000)) (PreH12 : ((0 : Int) <= nb)) (PreH13 : (nb <= 200000)) (PreH14 : (SegmentsBounded left)) (PreH15 : (SegmentsBounded right)) ,
  (intArray.undef_full retval nb)
  ** (SegArray.full b nb sorted)
  ** (SegArray.full a na left)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nb) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 (@List.nil Int) (0 : Int)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.undef_full (retval + ((0 : Int) * sizeof(INT))) (nb - (0 : Int)))
)

noncomputable def overlap_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nb)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref i «prefix»)
  ** (intArray.undef_full (pref + (i * sizeof(INT))) (nb - i))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = i) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 i) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted_2)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted_2 __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted_2 __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted_2)))
  ** (intArray.full pref i prefix_2)
  ** (((pref + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nb)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.undef_full (pref + (i * sizeof(INT))) (nb - i))
|--
  EX sorted_2 : (List (Int × Int)), EX x : Int,
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < nb) ” &&
  “ (((@Zlength Int) («prefix»)) = i) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» i) ”
  &&  (((pref + (i * sizeof(INT)))) # Int |-> (x))
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted_2)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted_2 __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted_2 __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted_2)))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
)

noncomputable def overlap_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (i - 1) «prefix» (0 : Int)) > ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Int) («prefix»)) = i)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left)) (PreH14 : (Permutation right sorted)) (PreH15 : (SegmentsBounded sorted)) (PreH16 : (SegmentsSortedByLeft sorted)) (PreH17 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (((pref + (i * sizeof(INT)))) # Int |-> ((Znth (i - 1) «prefix» (0 : Int))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref (i + 1) prefix_2)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) (nb - (i + 1)))
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (i - 1) «prefix» (0 : Int)) <= INT_MAX)) (PreH2 : (((@Prod.snd Int Int) ((Znth i sorted __default))) <= INT_MAX)) (PreH3 : (((@Prod.fst Int Int) ((Znth i sorted __default))) <= INT_MAX)) (PreH4 : ((Znth (i - 1) «prefix» (0 : Int)) >= INT_MIN)) (PreH5 : (((@Prod.snd Int Int) ((Znth i sorted __default))) >= INT_MIN)) (PreH6 : (((@Prod.fst Int Int) ((Znth i sorted __default))) >= INT_MIN)) (PreH7 : ((Znth (i - 1) «prefix» (0 : Int)) > ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (na = ((@Zlength (Int × Int)) (left)))) (PreH10 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH11 : ((0 : Int) < na)) (PreH12 : (na <= 200000)) (PreH13 : ((0 : Int) < nb)) (PreH14 : (nb <= 200000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < nb)) (PreH17 : (((@Zlength Int) («prefix»)) = i)) (PreH18 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH19 : (SegmentsBounded left)) (PreH20 : (Permutation right sorted)) (PreH21 : (SegmentsBounded sorted)) (PreH22 : (SegmentsSortedByLeft sorted)) (PreH23 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (((pref + (i * sizeof(INT)))) # Int |-> ((Znth (i - 1) «prefix» (0 : Int))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref (i + 1) prefix_2)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) (nb - (i + 1)))
)

noncomputable def overlap_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i = (0 : Int))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (intArray.full pref i «prefix»)
  ** (((pref + (i * sizeof(INT)))) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref (i + 1) prefix_2)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) (nb - (i + 1)))
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth i sorted __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth i sorted __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i sorted __default))) >= INT_MIN)) (PreH4 : (((@Prod.fst Int Int) ((Znth i sorted __default))) >= INT_MIN)) (PreH5 : (i = (0 : Int))) (PreH6 : (na = ((@Zlength (Int × Int)) (left)))) (PreH7 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH8 : ((0 : Int) < na)) (PreH9 : (na <= 200000)) (PreH10 : ((0 : Int) < nb)) (PreH11 : (nb <= 200000)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < nb)) (PreH14 : (((@Zlength Int) («prefix»)) = i)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (SegmentsBounded left)) (PreH17 : (Permutation right sorted)) (PreH18 : (SegmentsBounded sorted)) (PreH19 : (SegmentsSortedByLeft sorted)) (PreH20 : (PrefixRightMaxima sorted «prefix» i)) ,
  (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (intArray.full pref i «prefix»)
  ** (((pref + (i * sizeof(INT)))) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref (i + 1) prefix_2)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) (nb - (i + 1)))
)

noncomputable def overlap_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (i - 1) «prefix» (0 : Int)) <= ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Int) («prefix»)) = i)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left)) (PreH14 : (Permutation right sorted)) (PreH15 : (SegmentsBounded sorted)) (PreH16 : (SegmentsSortedByLeft sorted)) (PreH17 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (((pref + (i * sizeof(INT)))) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref (i + 1) prefix_2)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) (nb - (i + 1)))
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth i sorted __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth i sorted __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i sorted __default))) >= INT_MIN)) (PreH4 : (((@Prod.fst Int Int) ((Znth i sorted __default))) >= INT_MIN)) (PreH5 : ((Znth (i - 1) «prefix» (0 : Int)) <= ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH6 : (i ≠ (0 : Int))) (PreH7 : (na = ((@Zlength (Int × Int)) (left)))) (PreH8 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH9 : ((0 : Int) < na)) (PreH10 : (na <= 200000)) (PreH11 : ((0 : Int) < nb)) (PreH12 : (nb <= 200000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < nb)) (PreH15 : (((@Zlength Int) («prefix»)) = i)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (((pref + (i * sizeof(INT)))) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref (i + 1) prefix_2)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) (nb - (i + 1)))
)

noncomputable def overlap_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (PreH1 : (i >= nb)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref i «prefix»)
  ** (intArray.undef_full (pref + (i * sizeof(INT))) (nb - i))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= na) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (0 : Int) (0 : Int)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (PreH1 : (i >= nb)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref i «prefix»)
  ** (intArray.undef_full (pref + (i * sizeof(INT))) (nb - i))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= na) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (0 : Int) (0 : Int)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
)

noncomputable def overlap_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < na)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= na)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (((@Zlength Int) («prefix»)) = nb)) (PreH14 : (SegmentsBounded left)) (PreH15 : (Permutation right sorted)) (PreH16 : (SegmentsBounded sorted)) (PreH17 : (SegmentsSortedByLeft sorted)) (PreH18 : (PrefixRightMaxima sorted «prefix» nb)) (PreH19 : (DirectedOverlapMaximumPrefix left right i best)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref nb «prefix»)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nb) ” &&
  “ (nb <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) (0 : Int) nb) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (na : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < na)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= na)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (((@Zlength Int) («prefix»)) = nb)) (PreH14 : (SegmentsBounded left)) (PreH15 : (Permutation right sorted)) (PreH16 : (SegmentsBounded sorted)) (PreH17 : (SegmentsSortedByLeft sorted)) (PreH18 : (PrefixRightMaxima sorted «prefix» nb)) (PreH19 : (DirectedOverlapMaximumPrefix left right i best)) ,
  TT && emp 
|--
  “ (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) (0 : Int) nb) ”
  &&  emp
)

noncomputable def overlap_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (na : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < na)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= na)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (((@Zlength Int) («prefix»)) = nb)) (PreH14 : (SegmentsBounded left)) (PreH15 : (Permutation right sorted)) (PreH16 : (SegmentsBounded sorted)) (PreH17 : (SegmentsSortedByLeft sorted)) (PreH18 : (PrefixRightMaxima sorted «prefix» nb)) (PreH19 : (DirectedOverlapMaximumPrefix left right i best)) ,
  (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) (0 : Int) nb)

noncomputable def overlap_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref nb «prefix»)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (hi <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) lo hi) ”
  &&  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b (Z.quot (lo + hi) 2) ((@sublist (Int × Int)) ((0 : Int)) ((Z.quot (lo + hi) 2)) (sorted_2)))
  ** ((&((((b + ((Z.quot (lo + hi) 2) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth (Z.quot (lo + hi) 2) sorted_2 __default)))))
  ** ((&((((b + ((Z.quot (lo + hi) 2) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth (Z.quot (lo + hi) 2) sorted_2 __default)))))
  ** (SegArray.full (b + (((Z.quot (lo + hi) 2) + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - (Z.quot (lo + hi) 2)) - 1) ((@sublist (Int × Int)) (((Z.quot (lo + hi) 2) + 1)) (nb) (sorted_2)))
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (hi <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) lo hi) ”
  &&  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b (Z.quot (lo + hi) 2) ((@sublist (Int × Int)) ((0 : Int)) ((Z.quot (lo + hi) 2)) (sorted_2)))
  ** ((&((((b + ((Z.quot (lo + hi) 2) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth (Z.quot (lo + hi) 2) sorted_2 __default)))))
  ** ((&((((b + ((Z.quot (lo + hi) 2) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth (Z.quot (lo + hi) 2) sorted_2 __default)))))
  ** (SegArray.full (b + (((Z.quot (lo + hi) 2) + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - (Z.quot (lo + hi) 2)) - 1) ((@sublist (Int × Int)) (((Z.quot (lo + hi) 2) + 1)) (nb) (sorted_2)))
)

noncomputable def overlap_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (md : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.fst Int Int) ((Znth md sorted __default))) <= ((@Prod.fst Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= md)) (PreH12 : (md < hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b md ((@sublist (Int × Int)) ((0 : Int)) (md) (sorted)))
  ** ((&((((b + (md * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth md sorted __default)))))
  ** ((&((((b + (md * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth md sorted __default)))))
  ** (SegArray.full (b + ((md + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - md) - 1) ((@sublist (Int × Int)) ((md + 1)) (nb) (sorted)))
  ** (intArray.full pref nb «prefix»)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= (md + 1)) ” &&
  “ ((md + 1) <= hi) ” &&
  “ (hi <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) (md + 1) hi) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (md : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth md sorted __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth md sorted __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH4 : (((@Prod.fst Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH5 : (((@Prod.snd Int Int) ((Znth md sorted __default))) >= INT_MIN)) (PreH6 : (((@Prod.fst Int Int) ((Znth md sorted __default))) >= INT_MIN)) (PreH7 : (((@Prod.snd Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH8 : (((@Prod.fst Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH9 : (((@Prod.fst Int Int) ((Znth md sorted __default))) <= ((@Prod.fst Int Int) ((Znth i left __default))))) (PreH10 : (na = ((@Zlength (Int × Int)) (left)))) (PreH11 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH12 : ((0 : Int) < na)) (PreH13 : (na <= 200000)) (PreH14 : ((0 : Int) < nb)) (PreH15 : (nb <= 200000)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < na)) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= md)) (PreH20 : (md < hi)) (PreH21 : (hi <= nb)) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH25 : (((@Zlength Int) («prefix»)) = nb)) (PreH26 : (SegmentsBounded left)) (PreH27 : (Permutation right sorted)) (PreH28 : (SegmentsBounded sorted)) (PreH29 : (SegmentsSortedByLeft sorted)) (PreH30 : (PrefixRightMaxima sorted «prefix» nb)) (PreH31 : (DirectedOverlapMaximumPrefix left right i best)) (PreH32 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b md ((@sublist (Int × Int)) ((0 : Int)) (md) (sorted)))
  ** ((&((((b + (md * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth md sorted __default)))))
  ** ((&((((b + (md * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth md sorted __default)))))
  ** (SegArray.full (b + ((md + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - md) - 1) ((@sublist (Int × Int)) ((md + 1)) (nb) (sorted)))
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= (md + 1)) ” &&
  “ ((md + 1) <= hi) ” &&
  “ (hi <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) (md + 1) hi) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
)

noncomputable def overlap_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (md : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.fst Int Int) ((Znth md sorted __default))) > ((@Prod.fst Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= md)) (PreH12 : (md < hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b md ((@sublist (Int × Int)) ((0 : Int)) (md) (sorted)))
  ** ((&((((b + (md * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth md sorted __default)))))
  ** ((&((((b + (md * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth md sorted __default)))))
  ** (SegArray.full (b + ((md + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - md) - 1) ((@sublist (Int × Int)) ((md + 1)) (nb) (sorted)))
  ** (intArray.full pref nb «prefix»)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= md) ” &&
  “ (md <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) lo md) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (md : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth md sorted __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth md sorted __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH4 : (((@Prod.fst Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH5 : (((@Prod.snd Int Int) ((Znth md sorted __default))) >= INT_MIN)) (PreH6 : (((@Prod.fst Int Int) ((Znth md sorted __default))) >= INT_MIN)) (PreH7 : (((@Prod.snd Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH8 : (((@Prod.fst Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH9 : (((@Prod.fst Int Int) ((Znth md sorted __default))) > ((@Prod.fst Int Int) ((Znth i left __default))))) (PreH10 : (na = ((@Zlength (Int × Int)) (left)))) (PreH11 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH12 : ((0 : Int) < na)) (PreH13 : (na <= 200000)) (PreH14 : ((0 : Int) < nb)) (PreH15 : (nb <= 200000)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < na)) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= md)) (PreH20 : (md < hi)) (PreH21 : (hi <= nb)) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH25 : (((@Zlength Int) («prefix»)) = nb)) (PreH26 : (SegmentsBounded left)) (PreH27 : (Permutation right sorted)) (PreH28 : (SegmentsBounded sorted)) (PreH29 : (SegmentsSortedByLeft sorted)) (PreH30 : (PrefixRightMaxima sorted «prefix» nb)) (PreH31 : (DirectedOverlapMaximumPrefix left right i best)) (PreH32 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b md ((@sublist (Int × Int)) ((0 : Int)) (md) (sorted)))
  ** ((&((((b + (md * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth md sorted __default)))))
  ** ((&((((b + (md * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth md sorted __default)))))
  ** (SegArray.full (b + ((md + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - md) - 1) ((@sublist (Int × Int)) ((md + 1)) (nb) (sorted)))
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= md) ” &&
  “ (md <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) lo md) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
)

noncomputable def overlap_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (lo >= hi)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref nb «prefix»)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo = hi) ” &&
  “ (hi <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) lo hi) ”
  &&  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (lo >= hi)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo = hi) ” &&
  “ (hi <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) lo hi) ”
  &&  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted_2)
)

noncomputable def overlap_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) > best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) ” &&
  “ (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH4 : (((@Prod.fst Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH5 : (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) > best)) (PreH6 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH7 : (na = ((@Zlength (Int × Int)) (left)))) (PreH8 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH9 : ((0 : Int) < na)) (PreH10 : (na <= 200000)) (PreH11 : ((0 : Int) < nb)) (PreH12 : (nb <= 200000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < na)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo = hi)) (PreH17 : (hi <= nb)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000000)) (PreH20 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH21 : (((@Zlength Int) («prefix»)) = nb)) (PreH22 : (SegmentsBounded left)) (PreH23 : (Permutation right sorted)) (PreH24 : (SegmentsBounded sorted)) (PreH25 : (SegmentsSortedByLeft sorted)) (PreH26 : (PrefixRightMaxima sorted «prefix» nb)) (PreH27 : (DirectedOverlapMaximumPrefix left right i best)) (PreH28 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH29 : (lo ≠ (0 : Int))) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) ” &&
  “ (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
)

noncomputable def overlap_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) > best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) ” &&
  “ ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH4 : (((@Prod.fst Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH5 : ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) > best)) (PreH6 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH7 : (na = ((@Zlength (Int × Int)) (left)))) (PreH8 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH9 : ((0 : Int) < na)) (PreH10 : (na <= 200000)) (PreH11 : ((0 : Int) < nb)) (PreH12 : (nb <= 200000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < na)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo = hi)) (PreH17 : (hi <= nb)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000000)) (PreH20 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH21 : (((@Zlength Int) («prefix»)) = nb)) (PreH22 : (SegmentsBounded left)) (PreH23 : (Permutation right sorted)) (PreH24 : (SegmentsBounded sorted)) (PreH25 : (SegmentsSortedByLeft sorted)) (PreH26 : (PrefixRightMaxima sorted «prefix» nb)) (PreH27 : (DirectedOverlapMaximumPrefix left right i best)) (PreH28 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH29 : (lo ≠ (0 : Int))) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) ” &&
  “ ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
)

noncomputable def overlap_entail_wit_9_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) best) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH4 : (((@Prod.fst Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH5 : (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= best)) (PreH6 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH7 : (na = ((@Zlength (Int × Int)) (left)))) (PreH8 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH9 : ((0 : Int) < na)) (PreH10 : (na <= 200000)) (PreH11 : ((0 : Int) < nb)) (PreH12 : (nb <= 200000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < na)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo = hi)) (PreH17 : (hi <= nb)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000000)) (PreH20 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH21 : (((@Zlength Int) («prefix»)) = nb)) (PreH22 : (SegmentsBounded left)) (PreH23 : (Permutation right sorted)) (PreH24 : (SegmentsBounded sorted)) (PreH25 : (SegmentsSortedByLeft sorted)) (PreH26 : (PrefixRightMaxima sorted «prefix» nb)) (PreH27 : (DirectedOverlapMaximumPrefix left right i best)) (PreH28 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH29 : (lo ≠ (0 : Int))) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) best) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
)

noncomputable def overlap_entail_wit_9_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) best) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH4 : (((@Prod.fst Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH5 : ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= best)) (PreH6 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH7 : (na = ((@Zlength (Int × Int)) (left)))) (PreH8 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH9 : ((0 : Int) < na)) (PreH10 : (na <= 200000)) (PreH11 : ((0 : Int) < nb)) (PreH12 : (nb <= 200000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < na)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo = hi)) (PreH17 : (hi <= nb)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000000)) (PreH20 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH21 : (((@Zlength Int) («prefix»)) = nb)) (PreH22 : (SegmentsBounded left)) (PreH23 : (Permutation right sorted)) (PreH24 : (SegmentsBounded sorted)) (PreH25 : (SegmentsSortedByLeft sorted)) (PreH26 : (PrefixRightMaxima sorted «prefix» nb)) (PreH27 : (DirectedOverlapMaximumPrefix left right i best)) (PreH28 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH29 : (lo ≠ (0 : Int))) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) best) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
)

noncomputable def overlap_entail_wit_9_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (na = ((@Zlength (Int × Int)) (left)))) (PreH2 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH3 : ((0 : Int) < na)) (PreH4 : (na <= 200000)) (PreH5 : ((0 : Int) < nb)) (PreH6 : (nb <= 200000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < na)) (PreH9 : ((0 : Int) <= lo)) (PreH10 : (lo = hi)) (PreH11 : (hi <= nb)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 1000000000)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH15 : (((@Zlength Int) («prefix»)) = nb)) (PreH16 : (SegmentsBounded left)) (PreH17 : (Permutation right sorted)) (PreH18 : (SegmentsBounded sorted)) (PreH19 : (SegmentsSortedByLeft sorted)) (PreH20 : (PrefixRightMaxima sorted «prefix» nb)) (PreH21 : (DirectedOverlapMaximumPrefix left right i best)) (PreH22 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH23 : (lo = (0 : Int))) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref nb «prefix»)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) best) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH4 : (((@Prod.fst Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH5 : (na = ((@Zlength (Int × Int)) (left)))) (PreH6 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH7 : ((0 : Int) < na)) (PreH8 : (na <= 200000)) (PreH9 : ((0 : Int) < nb)) (PreH10 : (nb <= 200000)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < na)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo = hi)) (PreH15 : (hi <= nb)) (PreH16 : ((0 : Int) <= best)) (PreH17 : (best <= 1000000000)) (PreH18 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH19 : (((@Zlength Int) («prefix»)) = nb)) (PreH20 : (SegmentsBounded left)) (PreH21 : (Permutation right sorted)) (PreH22 : (SegmentsBounded sorted)) (PreH23 : (SegmentsSortedByLeft sorted)) (PreH24 : (PrefixRightMaxima sorted «prefix» nb)) (PreH25 : (DirectedOverlapMaximumPrefix left right i best)) (PreH26 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH27 : (lo = (0 : Int))) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) best) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
)

noncomputable def overlap_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (i >= na)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= na)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (((@Zlength Int) («prefix»)) = nb)) (PreH14 : (SegmentsBounded left)) (PreH15 : (Permutation right sorted)) (PreH16 : (SegmentsBounded sorted)) (PreH17 : (SegmentsSortedByLeft sorted)) (PreH18 : (PrefixRightMaxima sorted «prefix» nb)) (PreH19 : (DirectedOverlapMaximumPrefix left right i best)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
|--
  EX right_after : (List (Int × Int)),
  “ (((@Zlength (Int × Int)) (right_after)) = nb) ” &&
  “ (Permutation right right_after) ” &&
  “ (SegmentsBounded right_after) ” &&
  “ (DirectedOverlapMaximum left right best) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb right_after)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (na : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (i >= na)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= na)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (((@Zlength Int) («prefix»)) = nb)) (PreH14 : (SegmentsBounded left)) (PreH15 : (Permutation right sorted)) (PreH16 : (SegmentsBounded sorted)) (PreH17 : (SegmentsSortedByLeft sorted)) (PreH18 : (PrefixRightMaxima sorted «prefix» nb)) (PreH19 : (DirectedOverlapMaximumPrefix left right i best)) ,
  TT && emp 
|--
  “ (DirectedOverlapMaximum left right best) ”
  &&  emp
)

noncomputable def overlap_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (na : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (i >= na)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= na)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (((@Zlength Int) («prefix»)) = nb)) (PreH14 : (SegmentsBounded left)) (PreH15 : (Permutation right sorted)) (PreH16 : (SegmentsBounded sorted)) (PreH17 : (SegmentsSortedByLeft sorted)) (PreH18 : (PrefixRightMaxima sorted «prefix» nb)) (PreH19 : (DirectedOverlapMaximumPrefix left right i best)) ,
  (DirectedOverlapMaximum left right best)

noncomputable def overlap_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) ,
forall (PreH1 : (na = (0 : Int))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) <= na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) <= nb)) (PreH7 : (nb <= 200000)) (PreH8 : (SegmentsBounded left)) (PreH9 : (SegmentsBounded right)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb right)
|--
  EX right_after : (List (Int × Int)),
  “ (((@Zlength (Int × Int)) (right_after)) = nb) ” &&
  “ (Permutation right right_after) ” &&
  “ (SegmentsBounded right_after) ” &&
  “ (DirectedOverlapMaximum left right (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb right_after)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (na : Int) (nb : Int) ,
forall (PreH1 : (na = (0 : Int))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) <= na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) <= nb)) (PreH7 : (nb <= 200000)) (PreH8 : (SegmentsBounded left)) (PreH9 : (SegmentsBounded right)) ,
  TT && emp 
|--
  “ (DirectedOverlapMaximum left right (0 : Int)) ” &&
  “ (Permutation right right) ”
  &&  emp
)

noncomputable def overlap_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (na : Int) (nb : Int) ,
forall (PreH1 : (na = (0 : Int))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) <= na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) <= nb)) (PreH7 : (nb <= 200000)) (PreH8 : (SegmentsBounded left)) (PreH9 : (SegmentsBounded right)) ,
  (DirectedOverlapMaximum left right (0 : Int))

noncomputable def overlap_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (na : Int) (nb : Int) ,
forall (PreH1 : (na = (0 : Int))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) <= na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) <= nb)) (PreH7 : (nb <= 200000)) (PreH8 : (SegmentsBounded left)) (PreH9 : (SegmentsBounded right)) ,
  (Permutation right right)

noncomputable def overlap_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) ,
forall (PreH1 : (nb = (0 : Int))) (PreH2 : (na ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) <= na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left)) (PreH10 : (SegmentsBounded right)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb right)
|--
  EX right_after : (List (Int × Int)),
  “ (((@Zlength (Int × Int)) (right_after)) = nb) ” &&
  “ (Permutation right right_after) ” &&
  “ (SegmentsBounded right_after) ” &&
  “ (DirectedOverlapMaximum left right (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb right_after)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (na : Int) (nb : Int) ,
forall (PreH1 : (nb = (0 : Int))) (PreH2 : (na ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) <= na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left)) (PreH10 : (SegmentsBounded right)) ,
  TT && emp 
|--
  “ (DirectedOverlapMaximum left right (0 : Int)) ” &&
  “ (Permutation right right) ”
  &&  emp
)

noncomputable def overlap_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (na : Int) (nb : Int) ,
forall (PreH1 : (nb = (0 : Int))) (PreH2 : (na ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) <= na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left)) (PreH10 : (SegmentsBounded right)) ,
  (DirectedOverlapMaximum left right (0 : Int))

noncomputable def overlap_return_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (na : Int) (nb : Int) ,
forall (PreH1 : (nb = (0 : Int))) (PreH2 : (na ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) <= na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left)) (PreH10 : (SegmentsBounded right)) ,
  (Permutation right right)

noncomputable def overlap_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) ,
forall (PreH1 : (nb ≠ (0 : Int))) (PreH2 : (na ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) <= na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left)) (PreH10 : (SegmentsBounded right)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** (SegArray.full a na left)
  ** (SegArray.full b nb right)
|--
  “ (SegmentAllocationSize sizeof(struct "anonymous P087_1513F_swapping_problem struct 1") 1) ”
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) ,
forall (PreH1 : (nb <= INT_MAX)) (PreH2 : (na <= INT_MAX)) (PreH3 : (nb >= INT_MIN)) (PreH4 : (na >= INT_MIN)) (PreH5 : (nb ≠ (0 : Int))) (PreH6 : (na ≠ (0 : Int))) (PreH7 : (na = ((@Zlength (Int × Int)) (left)))) (PreH8 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH9 : ((0 : Int) <= na)) (PreH10 : (na <= 200000)) (PreH11 : ((0 : Int) <= nb)) (PreH12 : (nb <= 200000)) (PreH13 : (SegmentsBounded left)) (PreH14 : (SegmentsBounded right)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** (SegArray.full a na left)
  ** (SegArray.full b nb right)
|--
  “ (SegmentAllocationSize sizeof(struct "anonymous P087_1513F_swapping_problem struct 1") 1) ”
)

noncomputable def overlap_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) ,
forall (PreH1 : (nb <= INT_MAX)) (PreH2 : (na <= INT_MAX)) (PreH3 : (nb >= INT_MIN)) (PreH4 : (na >= INT_MIN)) (PreH5 : (nb ≠ (0 : Int))) (PreH6 : (na ≠ (0 : Int))) (PreH7 : (na = ((@Zlength (Int × Int)) (left)))) (PreH8 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH9 : ((0 : Int) <= na)) (PreH10 : (na <= 200000)) (PreH11 : ((0 : Int) <= nb)) (PreH12 : (nb <= 200000)) (PreH13 : (SegmentsBounded left)) (PreH14 : (SegmentsBounded right)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** (SegArray.full a na left)
  ** (SegArray.full b nb right)
|--
  “ (SegmentAllocationSize sizeof(struct "anonymous P087_1513F_swapping_problem struct 1") 1) ”

noncomputable def overlap_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) ,
forall (PreH1 : (nb ≠ (0 : Int))) (PreH2 : (na ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) <= na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left)) (PreH10 : (SegmentsBounded right)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb right)
|--
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ (SegmentAllocationSize sizeof(struct "anonymous P087_1513F_swapping_problem struct 1") 1) ” &&
  “ (SegmentsBounded right) ” &&
  “ (nb ≠ (0 : Int)) ” &&
  “ (na ≠ (0 : Int)) ” &&
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) <= na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) <= nb) ” &&
  “ (nb <= 200000) ” &&
  “ (SegmentsBounded left) ” &&
  “ (SegmentsBounded right) ”
  &&  (SegArray.full b nb right)
  ** (SegArray.full a na left)

noncomputable def overlap_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  overlap_partial_solve_wit_1_pure (programVariables := programVariables) -> overlap_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def overlap_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) ,
forall (PreH1 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH2 : (Permutation right sorted)) (PreH3 : (SegmentsBounded sorted)) (PreH4 : (SegmentsSortedByLeft sorted)) (PreH5 : (nb ≠ (0 : Int))) (PreH6 : (na ≠ (0 : Int))) (PreH7 : (na = ((@Zlength (Int × Int)) (left)))) (PreH8 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH9 : ((0 : Int) <= na)) (PreH10 : (na <= 200000)) (PreH11 : ((0 : Int) <= nb)) (PreH12 : (nb <= 200000)) (PreH13 : (SegmentsBounded left)) (PreH14 : (SegmentsBounded right)) ,
  (SegArray.full b nb sorted)
  ** (SegArray.full a na left)
|--
  “ ((0 : Int) <= nb) ” &&
  “ ((nb * sizeof(INT)) = (nb * sizeof(INT))) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = nb) ” &&
  “ (Permutation right sorted) ” &&
  “ (SegmentsBounded sorted) ” &&
  “ (SegmentsSortedByLeft sorted) ” &&
  “ (nb ≠ (0 : Int)) ” &&
  “ (na ≠ (0 : Int)) ” &&
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) <= na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) <= nb) ” &&
  “ (nb <= 200000) ” &&
  “ (SegmentsBounded left) ” &&
  “ (SegmentsBounded right) ”
  &&  (SegArray.full b nb sorted)
  ** (SegArray.full a na left)

noncomputable def overlap_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (intArray.full pref i «prefix»)
  ** (((pref + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  “ (i ≠ (0 : Int)) ” &&
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < nb) ” &&
  “ (((@Zlength Int) («prefix»)) = i) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted) ” &&
  “ (SegmentsBounded sorted) ” &&
  “ (SegmentsSortedByLeft sorted) ” &&
  “ (PrefixRightMaxima sorted «prefix» i) ”
  &&  (((pref + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth (i - 1) «prefix» (0 : Int))))
  ** (intArray.missing_i pref (i - 1) (0 : Int) i «prefix»)
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (((pref + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))

noncomputable def overlap_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (i - 1) «prefix» (0 : Int)) > ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Int) («prefix»)) = i)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left)) (PreH14 : (Permutation right sorted)) (PreH15 : (SegmentsBounded sorted)) (PreH16 : (SegmentsSortedByLeft sorted)) (PreH17 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (((pref + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  “ ((Znth (i - 1) «prefix» (0 : Int)) > ((@Prod.snd Int Int) ((Znth i sorted __default)))) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < nb) ” &&
  “ (((@Zlength Int) («prefix»)) = i) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted) ” &&
  “ (SegmentsBounded sorted) ” &&
  “ (SegmentsSortedByLeft sorted) ” &&
  “ (PrefixRightMaxima sorted «prefix» i) ”
  &&  (((pref + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth (i - 1) «prefix» (0 : Int))))
  ** (intArray.missing_i pref (i - 1) (0 : Int) i «prefix»)
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&((((b + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (((pref + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))

noncomputable def overlap_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (na = ((@Zlength (Int × Int)) (left)))) (PreH2 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH3 : ((0 : Int) < na)) (PreH4 : (na <= 200000)) (PreH5 : ((0 : Int) < nb)) (PreH6 : (nb <= 200000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < na)) (PreH9 : ((0 : Int) <= lo)) (PreH10 : (lo = hi)) (PreH11 : (hi <= nb)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 1000000000)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH15 : (((@Zlength Int) («prefix»)) = nb)) (PreH16 : (SegmentsBounded left)) (PreH17 : (Permutation right sorted)) (PreH18 : (SegmentsBounded sorted)) (PreH19 : (SegmentsSortedByLeft sorted)) (PreH20 : (PrefixRightMaxima sorted «prefix» nb)) (PreH21 : (DirectedOverlapMaximumPrefix left right i best)) (PreH22 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH23 : (lo ≠ (0 : Int))) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref nb «prefix»)
|--
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo = hi) ” &&
  “ (hi <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted) ” &&
  “ (SegmentsBounded sorted) ” &&
  “ (SegmentsSortedByLeft sorted) ” &&
  “ (PrefixRightMaxima sorted «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi) ” &&
  “ (lo ≠ (0 : Int)) ”
  &&  (((pref + ((lo - 1) * sizeof(INT)))) # Int |-> ((Znth (lo - 1) «prefix» (0 : Int))))
  ** (intArray.missing_i pref (lo - 1) (0 : Int) nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)

noncomputable def overlap_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  “ ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default)))) ” &&
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo = hi) ” &&
  “ (hi <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted) ” &&
  “ (SegmentsBounded sorted) ” &&
  “ (SegmentsSortedByLeft sorted) ” &&
  “ (PrefixRightMaxima sorted «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi) ” &&
  “ (lo ≠ (0 : Int)) ”
  &&  (((pref + ((lo - 1) * sizeof(INT)))) # Int |-> ((Znth (lo - 1) «prefix» (0 : Int))))
  ** (intArray.missing_i pref (lo - 1) (0 : Int) nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&((((a + (i * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)

noncomputable def overlap_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (best : Int) (pref : Int) ,
forall (PreH1 : (i >= na)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= na)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (((@Zlength Int) («prefix»)) = nb)) (PreH14 : (SegmentsBounded left)) (PreH15 : (Permutation right sorted)) (PreH16 : (SegmentsBounded sorted)) (PreH17 : (SegmentsSortedByLeft sorted)) (PreH18 : (PrefixRightMaxima sorted «prefix» nb)) (PreH19 : (DirectedOverlapMaximumPrefix left right i best)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref nb «prefix»)
|--
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (i >= na) ” &&
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= na) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted) ” &&
  “ (SegmentsBounded sorted) ” &&
  “ (SegmentsSortedByLeft sorted) ” &&
  “ (PrefixRightMaxima sorted «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ”
  &&  (intArray.full pref nb «prefix»)
  ** (SegArray.full a na left)
  ** (SegArray.full b nb sorted)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "ny" ) )) # Int |->_)
  ** ((( &( "nx" ) )) # Int |-> ((0 : Int)))
  ** (SegArray.undef_full retval_2 n)
  ** ((( &( "y" ) )) # Ptr |-> (retval_2))
  ** (SegArray.undef_full retval n)
  ** ((( &( "x" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "nx" ) )) # Int |->_)
  ** (SegArray.undef_full retval_2 n)
  ** ((( &( "y" ) )) # Ptr |-> (retval_2))
  ** (SegArray.undef_full retval n)
  ** ((( &( "x" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "base" ) )) # Int64 |->_)
  ** ((( &( "ny" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nx" ) )) # Int |-> ((0 : Int)))
  ** (SegArray.undef_full retval_2 n)
  ** ((( &( "y" ) )) # Ptr |-> (retval_2))
  ** (SegArray.undef_full retval n)
  ** ((( &( "x" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "base" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "ny" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nx" ) )) # Int |-> ((0 : Int)))
  ** (SegArray.undef_full retval_2 n)
  ** ((( &( "y" ) )) # Ptr |-> (retval_2))
  ** (SegArray.undef_full retval n)
  ** ((( &( "x" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= nx)) (PreH11 : (nx <= i)) (PreH12 : ((0 : Int) <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH15 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= (999999999 * i))) (PreH18 : (SolverScanState values b_data i base increasing decreasing)) (PreH19 : (SegmentsBounded increasing)) (PreH20 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** ((( &( "d" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int)))) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= nx)) (PreH11 : (nx <= i)) (PreH12 : ((0 : Int) <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH15 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= (999999999 * i))) (PreH18 : (SolverScanState values b_data i base increasing decreasing)) (PreH19 : (SegmentsBounded increasing)) (PreH20 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** ((( &( "d" ) )) # Int |-> (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d < (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |->_)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - nx) - 1))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ ((base - d) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (base - d)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d < (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "base" ) )) # Int64 |-> ((base - d)))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i values (0 : Int))))
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> ((Znth i b_data (0 : Int))))
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - nx) - 1))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ ((nx + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (nx + 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d < (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "base" ) )) # Int64 |-> ((base - d)))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i values (0 : Int))))
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> ((Znth i b_data (0 : Int))))
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - nx) - 1))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) >= (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= nx)) (PreH12 : (nx <= i)) (PreH13 : ((0 : Int) <= ny)) (PreH14 : (ny <= i)) (PreH15 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH16 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= (999999999 * i))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** ((( &( "d" ) )) # Int |-> (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d > (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |->_)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - ny) - 1))
|--
  “ ((base + d) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (base + d)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d > (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "base" ) )) # Int64 |-> ((base + d)))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i b_data (0 : Int))))
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> ((Znth i values (0 : Int))))
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - ny) - 1))
|--
  “ ((ny + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ny + 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d > (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "base" ) )) # Int64 |-> ((base + d)))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i b_data (0 : Int))))
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> ((Znth i values (0 : Int))))
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - ny) - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d < (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> ((nx + 1)))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "base" ) )) # Int64 |-> ((base - d)))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i values (0 : Int))))
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> ((Znth i b_data (0 : Int))))
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - nx) - 1))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d < (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> ((nx + 1)))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "base" ) )) # Int64 |-> ((base - d)))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i values (0 : Int))))
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> ((Znth i b_data (0 : Int))))
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - nx) - 1))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d > (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> ((ny + 1)))
  ** ((( &( "base" ) )) # Int64 |-> ((base + d)))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i b_data (0 : Int))))
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> ((Znth i values (0 : Int))))
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - ny) - 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d > (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> ((ny + 1)))
  ** ((( &( "base" ) )) # Int64 |-> ((base + d)))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i b_data (0 : Int))))
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> ((Znth i values (0 : Int))))
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - ny) - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) <= (0 : Int))) (PreH2 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) >= (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= nx)) (PreH13 : (nx <= i)) (PreH14 : ((0 : Int) <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH17 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH18 : ((0 : Int) <= base)) (PreH19 : (base <= (999999999 * i))) (PreH20 : (SolverScanState values b_data i base increasing decreasing)) (PreH21 : (SegmentsBounded increasing)) (PreH22 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) <= (0 : Int))) (PreH2 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) >= (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= nx)) (PreH13 : (nx <= i)) (PreH14 : ((0 : Int) <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH17 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH18 : ((0 : Int) <= base)) (PreH19 : (base <= (999999999 * i))) (PreH20 : (SolverScanState values b_data i base increasing decreasing)) (PreH21 : (SegmentsBounded increasing)) (PreH22 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= (999999999 * n))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH12 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((base - (2 * best)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (base - (2 * best))) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= (999999999 * n))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH12 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((2 * best) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * best)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= (999999999 * n))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH12 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (2 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 2) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  (SegArray.undef_full retval_2 n)
  ** (SegArray.undef_full retval n)
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  EX increasing : (List (Int × Int)), EX decreasing : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((@Zlength (Int × Int)) (increasing)) = (0 : Int)) ” &&
  “ (((@Zlength (Int × Int)) (decreasing)) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (999999999 * (0 : Int))) ” &&
  “ (SolverScanState values b_data (0 : Int) (0 : Int) increasing decreasing) ” &&
  “ (SegmentsBounded increasing) ” &&
  “ (SegmentsBounded decreasing) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full retval (0 : Int) increasing)
  ** (SegArray.undef_full (retval + ((0 : Int) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - (0 : Int)))
  ** (SegArray.full retval_2 (0 : Int) decreasing)
  ** (SegArray.undef_full (retval_2 + ((0 : Int) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - (0 : Int)))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  (SegArray.undef_full retval_2 n)
  ** (SegArray.undef_full retval n)
|--
  EX increasing : (List (Int × Int)), EX decreasing : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((@Zlength (Int × Int)) (increasing)) = (0 : Int)) ” &&
  “ (((@Zlength (Int × Int)) (decreasing)) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (999999999 * (0 : Int))) ” &&
  “ (SolverScanState values b_data (0 : Int) (0 : Int) increasing decreasing) ” &&
  “ (SegmentsBounded increasing) ” &&
  “ (SegmentsBounded decreasing) ”
  &&  (SegArray.full retval (0 : Int) increasing)
  ** (SegArray.undef_full (retval + ((0 : Int) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - (0 : Int)))
  ** (SegArray.full retval_2 (0 : Int) decreasing)
  ** (SegArray.undef_full (retval_2 + ((0 : Int) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - (0 : Int)))
)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) < (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= nx)) (PreH12 : (nx <= i)) (PreH13 : ((0 : Int) <= ny)) (PreH14 : (ny <= i)) (PreH15 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH16 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= (999999999 * i))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= i) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= i) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * i)) ” &&
  “ (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int)))) ” &&
  “ (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) < (0 : Int)) ” &&
  “ (SolverScanState values b_data i base increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_2)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |->_)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - nx) - 1))
  ** (SegArray.full y ny decreasing_2)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) < (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= nx)) (PreH12 : (nx <= i)) (PreH13 : ((0 : Int) <= ny)) (PreH14 : (ny <= i)) (PreH15 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH16 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= (999999999 * i))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)), EX x_2 : Int, EX x_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= i) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= i) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * i)) ” &&
  “ (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) < (0 : Int)) ” &&
  “ (SolverScanState values b_data i base increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (x_3))
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (x_2))
  ** (SegArray.full x nx increasing_2)
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - nx) - 1))
  ** (SegArray.full y ny decreasing_2)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) > (0 : Int))) (PreH2 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) >= (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= nx)) (PreH13 : (nx <= i)) (PreH14 : ((0 : Int) <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH17 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH18 : ((0 : Int) <= base)) (PreH19 : (base <= (999999999 * i))) (PreH20 : (SolverScanState values b_data i base increasing decreasing)) (PreH21 : (SegmentsBounded increasing)) (PreH22 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= i) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= i) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * i)) ” &&
  “ (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int)))) ” &&
  “ (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) > (0 : Int)) ” &&
  “ (SolverScanState values b_data i base increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_2)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing_2)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |->_)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - ny) - 1))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) > (0 : Int))) (PreH2 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) >= (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= nx)) (PreH13 : (nx <= i)) (PreH14 : ((0 : Int) <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH17 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH18 : ((0 : Int) <= base)) (PreH19 : (base <= (999999999 * i))) (PreH20 : (SolverScanState values b_data i base increasing decreasing)) (PreH21 : (SegmentsBounded increasing)) (PreH22 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)), EX x_2 : Int, EX x_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= i) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= i) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * i)) ” &&
  “ (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) > (0 : Int)) ” &&
  “ (SolverScanState values b_data i base increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> (x_3))
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> (x_2))
  ** (SegArray.full x nx increasing_2)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing_2)
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - ny) - 1))
)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d < (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i values (0 : Int))))
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> ((Znth i b_data (0 : Int))))
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - nx) - 1))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (nx + 1)) ” &&
  “ ((nx + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = (nx + 1)) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = ny) ” &&
  “ ((0 : Int) <= (base - d)) ” &&
  “ ((base - d) <= (999999999 * (i + 1))) ” &&
  “ (SolverScanState values b_data (i + 1) (base - d) increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x (nx + 1) increasing_2)
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - (nx + 1)))
  ** (SegArray.full y ny decreasing_2)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Znth i b_data (0 : Int)) <= INT_MAX)) (PreH2 : ((Znth i values (0 : Int)) <= INT_MAX)) (PreH3 : ((Znth i b_data (0 : Int)) >= INT_MIN)) (PreH4 : ((Znth i values (0 : Int)) >= INT_MIN)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= nx)) (PreH14 : (nx <= i)) (PreH15 : ((0 : Int) <= ny)) (PreH16 : (ny <= i)) (PreH17 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH18 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH19 : ((0 : Int) <= base)) (PreH20 : (base <= (999999999 * i))) (PreH21 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH22 : (d < (0 : Int))) (PreH23 : (SolverScanState values b_data i base increasing decreasing)) (PreH24 : (SegmentsBounded increasing)) (PreH25 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i values (0 : Int))))
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> ((Znth i b_data (0 : Int))))
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - nx) - 1))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (nx + 1)) ” &&
  “ ((nx + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = (nx + 1)) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = ny) ” &&
  “ ((0 : Int) <= (base - d)) ” &&
  “ ((base - d) <= (999999999 * (i + 1))) ” &&
  “ (SolverScanState values b_data (i + 1) (base - d) increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  (SegArray.full x (nx + 1) increasing_2)
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - (nx + 1)))
  ** (SegArray.full y ny decreasing_2)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d > (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i b_data (0 : Int))))
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> ((Znth i values (0 : Int))))
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - ny) - 1))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= (i + 1)) ” &&
  “ ((0 : Int) <= (ny + 1)) ” &&
  “ ((ny + 1) <= (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = (ny + 1)) ” &&
  “ ((0 : Int) <= (base + d)) ” &&
  “ ((base + d) <= (999999999 * (i + 1))) ” &&
  “ (SolverScanState values b_data (i + 1) (base + d) increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_2)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y (ny + 1) decreasing_2)
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - (ny + 1)))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= INT_MAX)) (PreH2 : ((Znth i b_data (0 : Int)) <= INT_MAX)) (PreH3 : ((Znth i values (0 : Int)) >= INT_MIN)) (PreH4 : ((Znth i b_data (0 : Int)) >= INT_MIN)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= nx)) (PreH14 : (nx <= i)) (PreH15 : ((0 : Int) <= ny)) (PreH16 : (ny <= i)) (PreH17 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH18 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH19 : ((0 : Int) <= base)) (PreH20 : (base <= (999999999 * i))) (PreH21 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH22 : (d > (0 : Int))) (PreH23 : (SolverScanState values b_data i base increasing decreasing)) (PreH24 : (SegmentsBounded increasing)) (PreH25 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i b_data (0 : Int))))
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |-> ((Znth i values (0 : Int))))
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - ny) - 1))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= (i + 1)) ” &&
  “ ((0 : Int) <= (ny + 1)) ” &&
  “ ((ny + 1) <= (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = (ny + 1)) ” &&
  “ ((0 : Int) <= (base + d)) ” &&
  “ ((base + d) <= (999999999 * (i + 1))) ” &&
  “ (SolverScanState values b_data (i + 1) (base + d) increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  (SegArray.full x nx increasing_2)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y (ny + 1) decreasing_2)
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - (ny + 1)))
)

noncomputable def solver_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) <= (0 : Int))) (PreH2 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) >= (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= nx)) (PreH13 : (nx <= i)) (PreH14 : ((0 : Int) <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH17 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH18 : ((0 : Int) <= base)) (PreH19 : (base <= (999999999 * i))) (PreH20 : (SolverScanState values b_data i base increasing decreasing)) (PreH21 : (SegmentsBounded increasing)) (PreH22 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= (i + 1)) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * (i + 1))) ” &&
  “ (SolverScanState values b_data (i + 1) base increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_2)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing_2)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) <= (0 : Int))) (PreH2 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) >= (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= nx)) (PreH13 : (nx <= i)) (PreH14 : ((0 : Int) <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH17 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH18 : ((0 : Int) <= base)) (PreH19 : (base <= (999999999 * i))) (PreH20 : (SolverScanState values b_data i base increasing decreasing)) (PreH21 : (SegmentsBounded increasing)) (PreH22 : (SegmentsBounded decreasing)) ,
  TT && emp 
|--
  “ (SolverScanState values b_data (i + 1) base increasing decreasing) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) <= (0 : Int))) (PreH2 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) >= (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= nx)) (PreH13 : (nx <= i)) (PreH14 : ((0 : Int) <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH17 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH18 : ((0 : Int) <= base)) (PreH19 : (base <= (999999999 * i))) (PreH20 : (SolverScanState values b_data i base increasing decreasing)) (PreH21 : (SegmentsBounded increasing)) (PreH22 : (SegmentsBounded decreasing)) ,
  (SolverScanState values b_data (i + 1) base increasing decreasing)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= nx)) (PreH11 : (nx <= i)) (PreH12 : ((0 : Int) <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH15 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= (999999999 * i))) (PreH18 : (SolverScanState values b_data i base increasing decreasing)) (PreH19 : (SegmentsBounded increasing)) (PreH20 : (SegmentsBounded decreasing)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n))))) ” &&
  “ (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n))))) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= n) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= n) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * n)) ” &&
  “ (base = (PairDistanceSum (values) (b_data))) ” &&
  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (n))) ” &&
  “ (SegmentsBounded (DecreasingIntervals (values) (b_data) (n))) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)))
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny (DecreasingIntervals (values) (b_data) (n)))
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= nx)) (PreH11 : (nx <= i)) (PreH12 : ((0 : Int) <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH15 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= (999999999 * i))) (PreH18 : (SolverScanState values b_data i base increasing decreasing)) (PreH19 : (SegmentsBounded increasing)) (PreH20 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (SegmentsBounded (DecreasingIntervals (values) (b_data) (n))) ” &&
  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (n))) ” &&
  “ (base = (PairDistanceSum (values) (b_data))) ” &&
  “ (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n))))) ” &&
  “ (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n))))) ”
  &&  (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)))
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny (DecreasingIntervals (values) (b_data) (n)))
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= nx)) (PreH11 : (nx <= i)) (PreH12 : ((0 : Int) <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH15 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= (999999999 * i))) (PreH18 : (SolverScanState values b_data i base increasing decreasing)) (PreH19 : (SegmentsBounded increasing)) (PreH20 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (SegmentsBounded (DecreasingIntervals (values) (b_data) (n))) ”

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= nx)) (PreH11 : (nx <= i)) (PreH12 : ((0 : Int) <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH15 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= (999999999 * i))) (PreH18 : (SolverScanState values b_data i base increasing decreasing)) (PreH19 : (SegmentsBounded increasing)) (PreH20 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (n))) ”

noncomputable def solver_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= nx)) (PreH11 : (nx <= i)) (PreH12 : ((0 : Int) <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH15 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= (999999999 * i))) (PreH18 : (SolverScanState values b_data i base increasing decreasing)) (PreH19 : (SegmentsBounded increasing)) (PreH20 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (base = (PairDistanceSum (values) (b_data))) ”

noncomputable def solver_entail_wit_5_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= nx)) (PreH11 : (nx <= i)) (PreH12 : ((0 : Int) <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH15 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= (999999999 * i))) (PreH18 : (SolverScanState values b_data i base increasing decreasing)) (PreH19 : (SegmentsBounded increasing)) (PreH20 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n))))) ”

noncomputable def solver_entail_wit_5_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= nx)) (PreH11 : (nx <= i)) (PreH12 : ((0 : Int) <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH15 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= (999999999 * i))) (PreH18 : (SolverScanState values b_data i base increasing decreasing)) (PreH19 : (SegmentsBounded increasing)) (PreH20 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n))))) ”

noncomputable def solver_entail_wit_5_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= nx)) (PreH11 : (nx <= i)) (PreH12 : ((0 : Int) <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH15 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= (999999999 * i))) (PreH18 : (SolverScanState values b_data i base increasing decreasing)) (PreH19 : (SegmentsBounded increasing)) (PreH20 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)))
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny (DecreasingIntervals (values) (b_data) (n)))
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))

noncomputable def solver_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) (retval : Int) (right_after : (List (Int × Int))) (retval_2 : Int) (right_after_2 : (List (Int × Int))) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (((@Zlength (Int × Int)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) right_after_2)) (PreH4 : (SegmentsBounded right_after_2)) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) retval_2)) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after)) (PreH10 : (SegmentsBounded right_after)) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval)) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : ((0 : Int) <= nx)) (PreH23 : (nx <= n)) (PreH24 : ((0 : Int) <= ny)) (PreH25 : (ny <= n)) (PreH26 : ((0 : Int) <= base)) (PreH27 : (base <= (999999999 * n))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)))) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)))) ,
  (SegArray.full y ny right_after)
  ** (SegArray.full x nx right_after_2)
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  EX increasing_after : (List (Int × Int)), EX decreasing_after : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (base = (PairDistanceSum (values) (b_data))) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * n)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 1000000000) ” &&
  “ (SwappingOverlapMaximum values b_data retval) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * retval))) ” &&
  “ (((@Zlength (Int × Int)) (increasing_after)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_after)) = ny) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing_after)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (nx : Int) (ny : Int) (base : Int) (retval : Int) (right_after : (List (Int × Int))) (retval_2 : Int) (right_after_2 : (List (Int × Int))) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (((@Zlength (Int × Int)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) right_after_2)) (PreH4 : (SegmentsBounded right_after_2)) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) retval_2)) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after)) (PreH10 : (SegmentsBounded right_after)) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval)) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : ((0 : Int) <= nx)) (PreH23 : (nx <= n)) (PreH24 : ((0 : Int) <= ny)) (PreH25 : (ny <= n)) (PreH26 : ((0 : Int) <= base)) (PreH27 : (base <= (999999999 * n))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)))) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * retval))) ” &&
  “ (SwappingOverlapMaximum values b_data retval) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (nx : Int) (ny : Int) (base : Int) (retval : Int) (right_after : (List (Int × Int))) (retval_2 : Int) (right_after_2 : (List (Int × Int))) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (((@Zlength (Int × Int)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) right_after_2)) (PreH4 : (SegmentsBounded right_after_2)) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) retval_2)) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after)) (PreH10 : (SegmentsBounded right_after)) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval)) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : ((0 : Int) <= nx)) (PreH23 : (nx <= n)) (PreH24 : ((0 : Int) <= ny)) (PreH25 : (ny <= n)) (PreH26 : ((0 : Int) <= base)) (PreH27 : (base <= (999999999 * n))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)))) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * retval)))

noncomputable def solver_entail_wit_6_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (nx : Int) (ny : Int) (base : Int) (retval : Int) (right_after : (List (Int × Int))) (retval_2 : Int) (right_after_2 : (List (Int × Int))) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (((@Zlength (Int × Int)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) right_after_2)) (PreH4 : (SegmentsBounded right_after_2)) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) retval_2)) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after)) (PreH10 : (SegmentsBounded right_after)) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval)) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : ((0 : Int) <= nx)) (PreH23 : (nx <= n)) (PreH24 : ((0 : Int) <= ny)) (PreH25 : (ny <= n)) (PreH26 : ((0 : Int) <= base)) (PreH27 : (base <= (999999999 * n))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)))) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)))) ,
  (SwappingOverlapMaximum values b_data retval)

noncomputable def solver_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) (retval : Int) (right_after : (List (Int × Int))) (retval_2 : Int) (right_after_2 : (List (Int × Int))) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (((@Zlength (Int × Int)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) right_after_2)) (PreH4 : (SegmentsBounded right_after_2)) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) retval_2)) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after)) (PreH10 : (SegmentsBounded right_after)) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval)) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : ((0 : Int) <= nx)) (PreH23 : (nx <= n)) (PreH24 : ((0 : Int) <= ny)) (PreH25 : (ny <= n)) (PreH26 : ((0 : Int) <= base)) (PreH27 : (base <= (999999999 * n))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)))) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)))) ,
  (SegArray.full y ny right_after)
  ** (SegArray.full x nx right_after_2)
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  EX increasing_after : (List (Int × Int)), EX decreasing_after : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (base = (PairDistanceSum (values) (b_data))) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * n)) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= 1000000000) ” &&
  “ (SwappingOverlapMaximum values b_data retval_2) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * retval_2))) ” &&
  “ (((@Zlength (Int × Int)) (increasing_after)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_after)) = ny) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing_after)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (nx : Int) (ny : Int) (base : Int) (retval : Int) (right_after : (List (Int × Int))) (retval_2 : Int) (right_after_2 : (List (Int × Int))) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (((@Zlength (Int × Int)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) right_after_2)) (PreH4 : (SegmentsBounded right_after_2)) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) retval_2)) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after)) (PreH10 : (SegmentsBounded right_after)) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval)) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : ((0 : Int) <= nx)) (PreH23 : (nx <= n)) (PreH24 : ((0 : Int) <= ny)) (PreH25 : (ny <= n)) (PreH26 : ((0 : Int) <= base)) (PreH27 : (base <= (999999999 * n))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)))) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * retval_2))) ” &&
  “ (SwappingOverlapMaximum values b_data retval_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (nx : Int) (ny : Int) (base : Int) (retval : Int) (right_after : (List (Int × Int))) (retval_2 : Int) (right_after_2 : (List (Int × Int))) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (((@Zlength (Int × Int)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) right_after_2)) (PreH4 : (SegmentsBounded right_after_2)) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) retval_2)) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after)) (PreH10 : (SegmentsBounded right_after)) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval)) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : ((0 : Int) <= nx)) (PreH23 : (nx <= n)) (PreH24 : ((0 : Int) <= ny)) (PreH25 : (ny <= n)) (PreH26 : ((0 : Int) <= base)) (PreH27 : (base <= (999999999 * n))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)))) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * retval_2)))

noncomputable def solver_entail_wit_6_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (nx : Int) (ny : Int) (base : Int) (retval : Int) (right_after : (List (Int × Int))) (retval_2 : Int) (right_after_2 : (List (Int × Int))) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (((@Zlength (Int × Int)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) right_after_2)) (PreH4 : (SegmentsBounded right_after_2)) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) retval_2)) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after)) (PreH10 : (SegmentsBounded right_after)) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval)) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : ((0 : Int) <= nx)) (PreH23 : (nx <= n)) (PreH24 : ((0 : Int) <= ny)) (PreH25 : (ny <= n)) (PreH26 : ((0 : Int) <= base)) (PreH27 : (base <= (999999999 * n))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)))) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)))) ,
  (SwappingOverlapMaximum values b_data retval_2)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= (999999999 * n))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH12 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best))) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)

noncomputable def solver_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "y" ) )) # Ptr |->_)
  ** (SegArray.undef_full retval n)
  ** ((( &( "x" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ (SegmentAllocationSize (n * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) n) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "y" ) )) # Ptr |->_)
  ** (SegArray.undef_full retval n)
  ** ((( &( "x" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ (SegmentAllocationSize (n * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) n) ”
)

noncomputable def solver_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "y" ) )) # Ptr |->_)
  ** (SegArray.undef_full retval n)
  ** ((( &( "x" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ (SegmentAllocationSize (n * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) n) ”

noncomputable def solver_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  (SegArray.undef_full retval n)
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ ((0 : Int) <= n) ” &&
  “ (SegmentAllocationSize (n * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) n) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (SegArray.undef_full retval n)
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_1_pure (programVariables := programVariables) -> solver_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 200000)) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "x" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ (SegmentAllocationSize (n * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) n) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "x" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ (SegmentAllocationSize (n * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) n) ”
)

noncomputable def solver_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "x" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ (SegmentAllocationSize (n * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) n) ”

noncomputable def solver_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 200000)) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ ((0 : Int) <= n) ” &&
  “ (SegmentAllocationSize (n * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) n) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_2_pure (programVariables := programVariables) -> solver_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= nx)) (PreH11 : (nx <= i)) (PreH12 : ((0 : Int) <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH15 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= (999999999 * i))) (PreH18 : (SolverScanState values b_data i base increasing decreasing)) (PreH19 : (SegmentsBounded increasing)) (PreH20 : (SegmentsBounded decreasing)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= i) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= i) ” &&
  “ (((@Zlength (Int × Int)) (increasing)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * i)) ” &&
  “ (SolverScanState values b_data i base increasing decreasing) ” &&
  “ (SegmentsBounded increasing) ” &&
  “ (SegmentsBounded decreasing) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= nx)) (PreH11 : (nx <= i)) (PreH12 : ((0 : Int) <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH15 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= (999999999 * i))) (PreH18 : (SolverScanState values b_data i base increasing decreasing)) (PreH19 : (SegmentsBounded increasing)) (PreH20 : (SegmentsBounded decreasing)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= i) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= i) ” &&
  “ (((@Zlength (Int × Int)) (increasing)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * i)) ” &&
  “ (SolverScanState values b_data i base increasing decreasing) ” &&
  “ (SegmentsBounded increasing) ” &&
  “ (SegmentsBounded decreasing) ”
  &&  (((b + (i * sizeof(INT)))) # Int |-> ((Znth i b_data (0 : Int))))
  ** (intArray.missing_i b i (0 : Int) n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d < (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |->_)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - nx) - 1))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= i) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= i) ” &&
  “ (((@Zlength (Int × Int)) (increasing)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * i)) ” &&
  “ (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int)))) ” &&
  “ (d < (0 : Int)) ” &&
  “ (SolverScanState values b_data i base increasing decreasing) ” &&
  “ (SegmentsBounded increasing) ” &&
  “ (SegmentsBounded decreasing) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |->_)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - nx) - 1))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d < (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i values (0 : Int))))
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - nx) - 1))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= i) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= i) ” &&
  “ (((@Zlength (Int × Int)) (increasing)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * i)) ” &&
  “ (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int)))) ” &&
  “ (d < (0 : Int)) ” &&
  “ (SolverScanState values b_data i base increasing decreasing) ” &&
  “ (SegmentsBounded increasing) ” &&
  “ (SegmentsBounded decreasing) ”
  &&  (((b + (i * sizeof(INT)))) # Int |-> ((Znth i b_data (0 : Int))))
  ** (intArray.missing_i b i (0 : Int) n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i values (0 : Int))))
  ** ((&((((x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - nx) - 1))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d > (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |->_)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - ny) - 1))
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= i) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= i) ” &&
  “ (((@Zlength (Int × Int)) (increasing)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * i)) ” &&
  “ (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int)))) ” &&
  “ (d > (0 : Int)) ” &&
  “ (SolverScanState values b_data i base increasing decreasing) ” &&
  “ (SegmentsBounded increasing) ” &&
  “ (SegmentsBounded decreasing) ”
  &&  (((b + (i * sizeof(INT)))) # Int |-> ((Znth i b_data (0 : Int))))
  ** (intArray.missing_i b i (0 : Int) n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |->_)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - ny) - 1))

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d > (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i b_data (0 : Int))))
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - ny) - 1))
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= i) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= i) ” &&
  “ (((@Zlength (Int × Int)) (increasing)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * i)) ” &&
  “ (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int)))) ” &&
  “ (d > (0 : Int)) ” &&
  “ (SolverScanState values b_data i base increasing decreasing) ” &&
  “ (SegmentsBounded increasing) ” &&
  “ (SegmentsBounded decreasing) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "l")) # Int |-> ((Znth i b_data (0 : Int))))
  ** ((&((((y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))) # struct "anonymous P087_1513F_swapping_problem struct 1") ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) ((n - ny) - 1))

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) (retval : Int) (right_after : (List (Int × Int))) ,
forall (PreH1 : (((@Zlength (Int × Int)) (right_after)) = ny)) (PreH2 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after)) (PreH3 : (SegmentsBounded right_after)) (PreH4 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= 1000000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH13 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH14 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH15 : ((0 : Int) <= nx)) (PreH16 : (nx <= n)) (PreH17 : ((0 : Int) <= ny)) (PreH18 : (ny <= n)) (PreH19 : ((0 : Int) <= base)) (PreH20 : (base <= (999999999 * n))) (PreH21 : (base = (PairDistanceSum (values) (b_data)))) (PreH22 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)))) (PreH23 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)))) ,
  (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)))
  ** (SegArray.full y ny right_after)
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (ny = ((@Zlength (Int × Int)) (right_after))) ” &&
  “ (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (((@Zlength Int) (values))))))) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= 200000) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= 200000) ” &&
  “ (SegmentsBounded right_after) ” &&
  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values))))) ” &&
  “ (((@Zlength (Int × Int)) (right_after)) = ny) ” &&
  “ (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after) ” &&
  “ (SegmentsBounded right_after) ” &&
  “ (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 1000000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n))))) ” &&
  “ (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n))))) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= n) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= n) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * n)) ” &&
  “ (base = (PairDistanceSum (values) (b_data))) ” &&
  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (n))) ” &&
  “ (SegmentsBounded (DecreasingIntervals (values) (b_data) (n))) ”
  &&  (SegArray.full y ny right_after)
  ** (SegArray.full x nx (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH8 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= n)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= n)) (PreH13 : ((0 : Int) <= base)) (PreH14 : (base <= (999999999 * n))) (PreH15 : (base = (PairDistanceSum (values) (b_data)))) (PreH16 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)))) (PreH17 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)))) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)))
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny (DecreasingIntervals (values) (b_data) (n)))
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n))))) ” &&
  “ (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n))))) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= 200000) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= 200000) ” &&
  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (n))) ” &&
  “ (SegmentsBounded (DecreasingIntervals (values) (b_data) (n))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n))))) ” &&
  “ (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n))))) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= n) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= n) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * n)) ” &&
  “ (base = (PairDistanceSum (values) (b_data))) ” &&
  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (n))) ” &&
  “ (SegmentsBounded (DecreasingIntervals (values) (b_data) (n))) ”
  &&  (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)))
  ** (SegArray.full y ny (DecreasingIntervals (values) (b_data) (n)))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))

noncomputable def solver_partial_solve_wit_11_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= (999999999 * n))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH12 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing_after)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (ny <= n) ” &&
  “ ((0 : Int) <= ny) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (base <= 9223372036854775807)) (PreH2 : (base >= (-9223372036854775808))) (PreH3 : (q_p_v <= INT_MAX)) (PreH4 : (p_p_v <= INT_MAX)) (PreH5 : (ny <= INT_MAX)) (PreH6 : (nx <= INT_MAX)) (PreH7 : (best <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (q_p_v >= INT_MIN)) (PreH10 : (p_p_v >= INT_MIN)) (PreH11 : (ny >= INT_MIN)) (PreH12 : (nx >= INT_MIN)) (PreH13 : (best >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (base = (PairDistanceSum (values) (b_data)))) (PreH20 : ((0 : Int) <= base)) (PreH21 : (base <= (999999999 * n))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (SwappingOverlapMaximum values b_data best)) (PreH25 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH26 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH27 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing_after)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= n) ”
)

noncomputable def solver_partial_solve_wit_11_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (base <= 9223372036854775807)) (PreH2 : (base >= (-9223372036854775808))) (PreH3 : (q_p_v <= INT_MAX)) (PreH4 : (p_p_v <= INT_MAX)) (PreH5 : (ny <= INT_MAX)) (PreH6 : (nx <= INT_MAX)) (PreH7 : (best <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (q_p_v >= INT_MIN)) (PreH10 : (p_p_v >= INT_MIN)) (PreH11 : (ny >= INT_MIN)) (PreH12 : (nx >= INT_MIN)) (PreH13 : (best >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (base = (PairDistanceSum (values) (b_data)))) (PreH20 : ((0 : Int) <= base)) (PreH21 : (base <= (999999999 * n))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (SwappingOverlapMaximum values b_data best)) (PreH25 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH26 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH27 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing_after)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ ((0 : Int) <= ny) ”

noncomputable def solver_partial_solve_wit_11_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (base <= 9223372036854775807)) (PreH2 : (base >= (-9223372036854775808))) (PreH3 : (q_p_v <= INT_MAX)) (PreH4 : (p_p_v <= INT_MAX)) (PreH5 : (ny <= INT_MAX)) (PreH6 : (nx <= INT_MAX)) (PreH7 : (best <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (q_p_v >= INT_MIN)) (PreH10 : (p_p_v >= INT_MIN)) (PreH11 : (ny >= INT_MIN)) (PreH12 : (nx >= INT_MIN)) (PreH13 : (best >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (base = (PairDistanceSum (values) (b_data)))) (PreH20 : ((0 : Int) <= base)) (PreH21 : (base <= (999999999 * n))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (SwappingOverlapMaximum values b_data best)) (PreH25 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH26 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH27 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing_after)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ (ny <= n) ”

noncomputable def solver_partial_solve_wit_11_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= (999999999 * n))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH12 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (SegArray.full y ny decreasing_after)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
|--
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= n) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_after)) = ny) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (base = (PairDistanceSum (values) (b_data))) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * n)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (SwappingOverlapMaximum values b_data best) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best))) ” &&
  “ (((@Zlength (Int × Int)) (increasing_after)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_after)) = ny) ”
  &&  (SegArray.full y ny decreasing_after)
  ** (SegArray.undef_full (y + (ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - ny))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_11_pure (programVariables := programVariables) -> solver_partial_solve_wit_11_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_12_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= (999999999 * n))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH12 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (nx <= n) ” &&
  “ ((0 : Int) <= nx) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (base <= 9223372036854775807)) (PreH2 : (base >= (-9223372036854775808))) (PreH3 : (q_p_v <= INT_MAX)) (PreH4 : (p_p_v <= INT_MAX)) (PreH5 : (ny <= INT_MAX)) (PreH6 : (nx <= INT_MAX)) (PreH7 : (best <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (q_p_v >= INT_MIN)) (PreH10 : (p_p_v >= INT_MIN)) (PreH11 : (ny >= INT_MIN)) (PreH12 : (nx >= INT_MIN)) (PreH13 : (best >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (base = (PairDistanceSum (values) (b_data)))) (PreH20 : ((0 : Int) <= base)) (PreH21 : (base <= (999999999 * n))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (SwappingOverlapMaximum values b_data best)) (PreH25 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH26 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH27 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= n) ”
)

noncomputable def solver_partial_solve_wit_12_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (base <= 9223372036854775807)) (PreH2 : (base >= (-9223372036854775808))) (PreH3 : (q_p_v <= INT_MAX)) (PreH4 : (p_p_v <= INT_MAX)) (PreH5 : (ny <= INT_MAX)) (PreH6 : (nx <= INT_MAX)) (PreH7 : (best <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (q_p_v >= INT_MIN)) (PreH10 : (p_p_v >= INT_MIN)) (PreH11 : (ny >= INT_MIN)) (PreH12 : (nx >= INT_MIN)) (PreH13 : (best >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (base = (PairDistanceSum (values) (b_data)))) (PreH20 : ((0 : Int) <= base)) (PreH21 : (base <= (999999999 * n))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (SwappingOverlapMaximum values b_data best)) (PreH25 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH26 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH27 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((0 : Int) <= nx) ”

noncomputable def solver_partial_solve_wit_12_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (base <= 9223372036854775807)) (PreH2 : (base >= (-9223372036854775808))) (PreH3 : (q_p_v <= INT_MAX)) (PreH4 : (p_p_v <= INT_MAX)) (PreH5 : (ny <= INT_MAX)) (PreH6 : (nx <= INT_MAX)) (PreH7 : (best <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (q_p_v >= INT_MIN)) (PreH10 : (p_p_v >= INT_MIN)) (PreH11 : (ny >= INT_MIN)) (PreH12 : (nx >= INT_MIN)) (PreH13 : (best >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (base = (PairDistanceSum (values) (b_data)))) (PreH20 : ((0 : Int) <= base)) (PreH21 : (base <= (999999999 * n))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (SwappingOverlapMaximum values b_data best)) (PreH25 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH26 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH27 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (nx <= n) ”

noncomputable def solver_partial_solve_wit_12_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (x : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= (999999999 * n))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH12 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
|--
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= n) ” &&
  “ (((@Zlength (Int × Int)) (increasing_after)) = nx) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (base = (PairDistanceSum (values) (b_data))) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * n)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (SwappingOverlapMaximum values b_data best) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best))) ” &&
  “ (((@Zlength (Int × Int)) (increasing_after)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_after)) = ny) ”
  &&  (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))) (n - nx))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_12_pure (programVariables := programVariables) -> solver_partial_solve_wit_12_aux (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_overlap_safety_wit_1 : overlap_safety_wit_1 (programVariables := programVariables)
  proof_of_overlap_safety_wit_2 : overlap_safety_wit_2 (programVariables := programVariables)
  proof_of_overlap_safety_wit_3 : overlap_safety_wit_3 (programVariables := programVariables)
  proof_of_overlap_safety_wit_4 : overlap_safety_wit_4 (programVariables := programVariables)
  proof_of_overlap_safety_wit_5 : overlap_safety_wit_5 (programVariables := programVariables)
  proof_of_overlap_safety_wit_6 : overlap_safety_wit_6 (programVariables := programVariables)
  proof_of_overlap_safety_wit_7 : overlap_safety_wit_7 (programVariables := programVariables)
  proof_of_overlap_safety_wit_8 : overlap_safety_wit_8 (programVariables := programVariables)
  proof_of_overlap_safety_wit_9 : overlap_safety_wit_9 (programVariables := programVariables)
  proof_of_overlap_safety_wit_10 : overlap_safety_wit_10 (programVariables := programVariables)
  proof_of_overlap_safety_wit_11 : overlap_safety_wit_11 (programVariables := programVariables)
  proof_of_overlap_safety_wit_12 : overlap_safety_wit_12 (programVariables := programVariables)
  proof_of_overlap_safety_wit_13 : overlap_safety_wit_13 (programVariables := programVariables)
  proof_of_overlap_safety_wit_14 : overlap_safety_wit_14 (programVariables := programVariables)
  proof_of_overlap_safety_wit_15 : overlap_safety_wit_15 (programVariables := programVariables)
  proof_of_overlap_safety_wit_16 : overlap_safety_wit_16 (programVariables := programVariables)
  proof_of_overlap_safety_wit_17 : overlap_safety_wit_17 (programVariables := programVariables)
  proof_of_overlap_safety_wit_18 : overlap_safety_wit_18 (programVariables := programVariables)
  proof_of_overlap_safety_wit_19 : overlap_safety_wit_19 (programVariables := programVariables)
  proof_of_overlap_safety_wit_20 : overlap_safety_wit_20 (programVariables := programVariables)
  proof_of_overlap_safety_wit_21 : overlap_safety_wit_21 (programVariables := programVariables)
  proof_of_overlap_safety_wit_22 : overlap_safety_wit_22 (programVariables := programVariables)
  proof_of_overlap_safety_wit_23 : overlap_safety_wit_23 (programVariables := programVariables)
  proof_of_overlap_safety_wit_24 : overlap_safety_wit_24 (programVariables := programVariables)
  proof_of_overlap_safety_wit_25 : overlap_safety_wit_25 (programVariables := programVariables)
  proof_of_overlap_safety_wit_28 : overlap_safety_wit_28 (programVariables := programVariables)
  proof_of_overlap_safety_wit_29 : overlap_safety_wit_29 (programVariables := programVariables)
  proof_of_overlap_safety_wit_30 : overlap_safety_wit_30 (programVariables := programVariables)
  proof_of_overlap_safety_wit_31 : overlap_safety_wit_31 (programVariables := programVariables)
  proof_of_overlap_safety_wit_32 : overlap_safety_wit_32 (programVariables := programVariables)
  proof_of_overlap_safety_wit_33 : overlap_safety_wit_33 (programVariables := programVariables)
  proof_of_overlap_safety_wit_34 : overlap_safety_wit_34 (programVariables := programVariables)
  proof_of_overlap_safety_wit_35 : overlap_safety_wit_35 (programVariables := programVariables)
  proof_of_overlap_safety_wit_36 : overlap_safety_wit_36 (programVariables := programVariables)
  proof_of_overlap_safety_wit_37 : overlap_safety_wit_37 (programVariables := programVariables)
  proof_of_overlap_partial_solve_wit_1 : overlap_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_overlap_partial_solve_wit_2 : overlap_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_overlap_partial_solve_wit_3 : overlap_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_overlap_partial_solve_wit_4 : overlap_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_overlap_partial_solve_wit_5 : overlap_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_overlap_partial_solve_wit_6 : overlap_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_overlap_partial_solve_wit_7 : overlap_partial_solve_wit_7 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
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
  proof_of_overlap_safety_wit_26 : overlap_safety_wit_26 (programVariables := programVariables)
  proof_of_overlap_safety_wit_27 : overlap_safety_wit_27 (programVariables := programVariables)
  proof_of_overlap_entail_wit_1 : overlap_entail_wit_1 (programVariables := programVariables)
  proof_of_overlap_entail_wit_2 : overlap_entail_wit_2 (programVariables := programVariables)
  proof_of_overlap_entail_wit_3_1 : overlap_entail_wit_3_1 (programVariables := programVariables)
  proof_of_overlap_entail_wit_3_2 : overlap_entail_wit_3_2 (programVariables := programVariables)
  proof_of_overlap_entail_wit_3_3 : overlap_entail_wit_3_3 (programVariables := programVariables)
  proof_of_overlap_entail_wit_4 : overlap_entail_wit_4 (programVariables := programVariables)
  proof_of_overlap_entail_wit_5 : overlap_entail_wit_5 (programVariables := programVariables)
  proof_of_overlap_entail_wit_6 : overlap_entail_wit_6 (programVariables := programVariables)
  proof_of_overlap_entail_wit_7_1 : overlap_entail_wit_7_1 (programVariables := programVariables)
  proof_of_overlap_entail_wit_7_2 : overlap_entail_wit_7_2 (programVariables := programVariables)
  proof_of_overlap_entail_wit_8 : overlap_entail_wit_8 (programVariables := programVariables)
  proof_of_overlap_entail_wit_9_1 : overlap_entail_wit_9_1 (programVariables := programVariables)
  proof_of_overlap_entail_wit_9_2 : overlap_entail_wit_9_2 (programVariables := programVariables)
  proof_of_overlap_entail_wit_9_3 : overlap_entail_wit_9_3 (programVariables := programVariables)
  proof_of_overlap_entail_wit_9_4 : overlap_entail_wit_9_4 (programVariables := programVariables)
  proof_of_overlap_entail_wit_9_5 : overlap_entail_wit_9_5 (programVariables := programVariables)
  proof_of_overlap_return_wit_1 : overlap_return_wit_1 (programVariables := programVariables)
  proof_of_overlap_return_wit_2 : overlap_return_wit_2 (programVariables := programVariables)
  proof_of_overlap_return_wit_3 : overlap_return_wit_3 (programVariables := programVariables)
  proof_of_overlap_partial_solve_wit_1_pure : overlap_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_11_pure : solver_partial_solve_wit_11_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_12_pure : solver_partial_solve_wit_12_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal
