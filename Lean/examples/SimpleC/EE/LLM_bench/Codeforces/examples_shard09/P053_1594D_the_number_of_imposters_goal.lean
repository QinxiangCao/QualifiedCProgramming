import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P053_1594D_the_number_of_imposters_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (m <= 500000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))))) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (((@Zlength Int) (comment_sources)) = m)) (PreH7 : (((@Zlength Int) (comment_targets)) = m)) (PreH8 : (((@Zlength Int) (comment_kinds)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full_shape head (n + 1))
  ** (intArray.full_shape nxt (2 * m))
  ** (intArray.full_shape «to» (2 * m))
  ** (intArray.full_shape wt (2 * m))
  ** (intArray.full_shape color (n + 1))
  ** (intArray.full_shape stack_ (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  (intArray.full head (n + 1) ((@replace_Znth Int) (v) ((-1)) (hs)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  (intArray.full head (n + 1) ((@replace_Znth Int) (v) ((-1)) (hs)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  ((( &( "e" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  ((( &( "e" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))
  ** (intArray.full comment_v m comment_targets)
  ** ((( &( "v" ) )) # Int |-> ((Znth i comment_targets (0 : Int))))
  ** (intArray.full comment_u m comment_sources)
  ** ((( &( "u" ) )) # Int |-> ((Znth i comment_sources (0 : Int))))
  ** ((( &( "e" ) )) # Int |-> ((2 * i)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))
  ** (intArray.full comment_v m comment_targets)
  ** ((( &( "v" ) )) # Int |-> ((Znth i comment_targets (0 : Int))))
  ** (intArray.full comment_u m comment_sources)
  ** ((( &( "u" ) )) # Int |-> ((Znth i comment_sources (0 : Int))))
  ** ((( &( "e" ) )) # Int |-> ((2 * i)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full comment_v m comment_targets)
  ** ((( &( "v" ) )) # Int |-> ((Znth i comment_targets (0 : Int))))
  ** (intArray.full comment_u m comment_sources)
  ** ((( &( "u" ) )) # Int |-> ((Znth i comment_sources (0 : Int))))
  ** ((( &( "e" ) )) # Int |-> ((2 * i)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full comment_v m comment_targets)
  ** ((( &( "v" ) )) # Int |-> ((Znth i comment_targets (0 : Int))))
  ** (intArray.full comment_u m comment_sources)
  ** ((( &( "u" ) )) # Int |-> ((Znth i comment_sources (0 : Int))))
  ** ((( &( "e" ) )) # Int |-> ((2 * i)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full wt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full comment_v m comment_targets)
  ** ((( &( "v" ) )) # Int |-> ((Znth i comment_targets (0 : Int))))
  ** (intArray.full comment_u m comment_sources)
  ** ((( &( "u" ) )) # Int |-> ((Znth i comment_sources (0 : Int))))
  ** ((( &( "e" ) )) # Int |-> ((2 * i)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full wt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full comment_v m comment_targets)
  ** ((( &( "v" ) )) # Int |-> ((Znth i comment_targets (0 : Int))))
  ** (intArray.full comment_u m comment_sources)
  ** ((( &( "u" ) )) # Int |-> ((Znth i comment_sources (0 : Int))))
  ** ((( &( "e" ) )) # Int |-> ((2 * i)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full nxt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth (Znth i comment_targets (0 : Int)) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))))
  ** (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full comment_v m comment_targets)
  ** ((( &( "v" ) )) # Int |-> ((Znth i comment_targets (0 : Int))))
  ** (intArray.full comment_u m comment_sources)
  ** ((( &( "u" ) )) # Int |-> ((Znth i comment_sources (0 : Int))))
  ** ((( &( "e" ) )) # Int |-> ((2 * i)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full nxt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth (Znth i comment_targets (0 : Int)) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))))
  ** (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full comment_v m comment_targets)
  ** ((( &( "v" ) )) # Int |-> ((Znth i comment_targets (0 : Int))))
  ** (intArray.full comment_u m comment_sources)
  ** ((( &( "u" ) )) # Int |-> ((Znth i comment_sources (0 : Int))))
  ** ((( &( "e" ) )) # Int |-> ((2 * i)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_targets (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth (Znth i comment_targets (0 : Int)) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_targets (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth (Znth i comment_targets (0 : Int)) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  (intArray.full color (n + 1) ((@replace_Znth Int) (v) ((-1)) (cs)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  (intArray.full color (n + 1) ((@replace_Znth Int) (v) ((-1)) (cs)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  ((( &( "s" ) )) # Int |->_)
  ** ((( &( "total" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (s <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= (n + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (ForwardStar n m m hs ns ts ws comments)) (PreH16 : (ForwardStarRanges n m hs ns ts ws)) (PreH17 : (ColourValues n cs)) (PreH18 : (ParityRespected comments cs)) (PreH19 : (ColouredClosed comments cs)) (PreH20 : (MaxImpostersOn n comments cs total)) (PreH21 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH22 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full color (n + 1) cs)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth s cs (0 : Int)) < (0 : Int))) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1))) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments)) (PreH17 : (ForwardStarRanges n m hs ns ts ws)) (PreH18 : (ColourValues n cs)) (PreH19 : (ParityRespected comments cs)) (PreH20 : (ColouredClosed comments cs)) (PreH21 : (MaxImpostersOn n comments cs total)) (PreH22 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH23 : (((@Zlength Int) (ks)) = (n + 1))) ,
  ((( &( "top" ) )) # Int |->_)
  ** (intArray.full color (n + 1) cs)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth s cs (0 : Int)) < (0 : Int))) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1))) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments)) (PreH17 : (ForwardStarRanges n m hs ns ts ws)) (PreH18 : (ColourValues n cs)) (PreH19 : (ParityRespected comments cs)) (PreH20 : (ColouredClosed comments cs)) (PreH21 : (MaxImpostersOn n comments cs total)) (PreH22 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH23 : (((@Zlength Int) (ks)) = (n + 1))) ,
  ((( &( "top" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full color (n + 1) cs)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth s cs (0 : Int)) < (0 : Int))) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1))) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments)) (PreH17 : (ForwardStarRanges n m hs ns ts ws)) (PreH18 : (ColourValues n cs)) (PreH19 : (ParityRespected comments cs)) (PreH20 : (ColouredClosed comments cs)) (PreH21 : (MaxImpostersOn n comments cs total)) (PreH22 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH23 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full stack_ (n + 1) ((@replace_Znth Int) ((0 : Int)) (s) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) (s) ((0 : Int)) (cs)))
  ** ((( &( "top" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
|--
  “ (((0 : Int) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + 1)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth s cs (0 : Int)) < (0 : Int))) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1))) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments)) (PreH17 : (ForwardStarRanges n m hs ns ts ws)) (PreH18 : (ColourValues n cs)) (PreH19 : (ParityRespected comments cs)) (PreH20 : (ColouredClosed comments cs)) (PreH21 : (MaxImpostersOn n comments cs total)) (PreH22 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH23 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full stack_ (n + 1) ((@replace_Znth Int) ((0 : Int)) (s) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) (s) ((0 : Int)) (cs)))
  ** ((( &( "top" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth s cs (0 : Int)) < (0 : Int))) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1))) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments)) (PreH17 : (ForwardStarRanges n m hs ns ts ws)) (PreH18 : (ColourValues n cs)) (PreH19 : (ParityRespected comments cs)) (PreH20 : (ColouredClosed comments cs)) (PreH21 : (MaxImpostersOn n comments cs total)) (PreH22 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH23 : (((@Zlength Int) (ks)) = (n + 1))) ,
  ((( &( "c1" ) )) # Int |->_)
  ** ((( &( "c0" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full stack_ (n + 1) ((@replace_Znth Int) ((0 : Int)) (s) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) (s) ((0 : Int)) (cs)))
  ** ((( &( "top" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth s cs (0 : Int)) < (0 : Int))) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1))) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments)) (PreH17 : (ForwardStarRanges n m hs ns ts ws)) (PreH18 : (ColourValues n cs)) (PreH19 : (ParityRespected comments cs)) (PreH20 : (ColouredClosed comments cs)) (PreH21 : (MaxImpostersOn n comments cs total)) (PreH22 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH23 : (((@Zlength Int) (ks)) = (n + 1))) ,
  ((( &( "c0" ) )) # Int |->_)
  ** (intArray.full stack_ (n + 1) ((@replace_Znth Int) ((0 : Int)) (s) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) (s) ((0 : Int)) (cs)))
  ** ((( &( "top" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (((@Zlength Int) (comment_sources)) = m)) (PreH7 : (((@Zlength Int) (comment_targets)) = m)) (PreH8 : (((@Zlength Int) (comment_kinds)) = m)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= n)) (PreH14 : ((0 : Int) <= top)) (PreH15 : (top <= n)) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH20 : (((@Zlength Int) (before)) = (n + 1))) (PreH21 : (((@Zlength Int) (ks)) = (n + 1))) (PreH22 : (ColourValues n before)) (PreH23 : (ParityRespected comments before)) (PreH24 : (ColouredClosed comments before)) (PreH25 : (MaxImpostersOn n comments before total)) (PreH26 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH27 : ((Znth s before (0 : Int)) = (-1))) (PreH28 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH29 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH30 : (ForwardStar n m m hs ns ts ws comments)) (PreH31 : (ForwardStarRanges n m hs ns ts ws)) (PreH32 : (top ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((top - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (top - 1)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (((@Zlength Int) (comment_sources)) = m)) (PreH7 : (((@Zlength Int) (comment_targets)) = m)) (PreH8 : (((@Zlength Int) (comment_kinds)) = m)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= n)) (PreH14 : ((0 : Int) <= top)) (PreH15 : (top <= n)) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH20 : (((@Zlength Int) (before)) = (n + 1))) (PreH21 : (((@Zlength Int) (ks)) = (n + 1))) (PreH22 : (ColourValues n before)) (PreH23 : (ParityRespected comments before)) (PreH24 : (ColouredClosed comments before)) (PreH25 : (MaxImpostersOn n comments before total)) (PreH26 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH27 : ((Znth s before (0 : Int)) = (-1))) (PreH28 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH29 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH30 : (ForwardStar n m m hs ns ts ws comments)) (PreH31 : (ForwardStarRanges n m hs ns ts ws)) (PreH32 : (top ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (((@Zlength Int) (comment_sources)) = m)) (PreH7 : (((@Zlength Int) (comment_targets)) = m)) (PreH8 : (((@Zlength Int) (comment_kinds)) = m)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= n)) (PreH14 : ((0 : Int) <= top)) (PreH15 : (top <= n)) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH20 : (((@Zlength Int) (before)) = (n + 1))) (PreH21 : (((@Zlength Int) (ks)) = (n + 1))) (PreH22 : (ColourValues n before)) (PreH23 : (ParityRespected comments before)) (PreH24 : (ColouredClosed comments before)) (PreH25 : (MaxImpostersOn n comments before total)) (PreH26 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH27 : ((Znth s before (0 : Int)) = (-1))) (PreH28 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH29 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH30 : (ForwardStar n m m hs ns ts ws comments)) (PreH31 : (ForwardStarRanges n m hs ns ts ws)) (PreH32 : (top ≠ (0 : Int))) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
  ** ((( &( "u" ) )) # Int |-> ((Znth (top - 1) ks (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "top" ) )) # Int |-> ((top - 1)))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth (top - 1) ks (0 : Int)) cs (0 : Int)) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : ((0 : Int) <= top)) (PreH16 : (top <= n)) (PreH17 : ((0 : Int) <= c0)) (PreH18 : ((0 : Int) <= c1)) (PreH19 : ((c0 + c1) <= n)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (before)) = (n + 1))) (PreH22 : (((@Zlength Int) (ks)) = (n + 1))) (PreH23 : (ColourValues n before)) (PreH24 : (ParityRespected comments before)) (PreH25 : (ColouredClosed comments before)) (PreH26 : (MaxImpostersOn n comments before total)) (PreH27 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH28 : ((Znth s before (0 : Int)) = (-1))) (PreH29 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH31 : (ForwardStar n m m hs ns ts ws comments)) (PreH32 : (ForwardStarRanges n m hs ns ts ws)) (PreH33 : (top ≠ (0 : Int))) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
  ** ((( &( "u" ) )) # Int |-> ((Znth (top - 1) ks (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "top" ) )) # Int |-> ((top - 1)))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
|--
  “ ((c0 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c0 + 1)) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth (top - 1) ks (0 : Int)) cs (0 : Int)) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : ((0 : Int) <= top)) (PreH16 : (top <= n)) (PreH17 : ((0 : Int) <= c0)) (PreH18 : ((0 : Int) <= c1)) (PreH19 : ((c0 + c1) <= n)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (before)) = (n + 1))) (PreH22 : (((@Zlength Int) (ks)) = (n + 1))) (PreH23 : (ColourValues n before)) (PreH24 : (ParityRespected comments before)) (PreH25 : (ColouredClosed comments before)) (PreH26 : (MaxImpostersOn n comments before total)) (PreH27 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH28 : ((Znth s before (0 : Int)) = (-1))) (PreH29 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH31 : (ForwardStar n m m hs ns ts ws comments)) (PreH32 : (ForwardStarRanges n m hs ns ts ws)) (PreH33 : (top ≠ (0 : Int))) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
  ** ((( &( "u" ) )) # Int |-> ((Znth (top - 1) ks (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "top" ) )) # Int |-> ((top - 1)))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth (top - 1) ks (0 : Int)) cs (0 : Int)) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : ((0 : Int) <= top)) (PreH16 : (top <= n)) (PreH17 : ((0 : Int) <= c0)) (PreH18 : ((0 : Int) <= c1)) (PreH19 : ((c0 + c1) <= n)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (before)) = (n + 1))) (PreH22 : (((@Zlength Int) (ks)) = (n + 1))) (PreH23 : (ColourValues n before)) (PreH24 : (ParityRespected comments before)) (PreH25 : (ColouredClosed comments before)) (PreH26 : (MaxImpostersOn n comments before total)) (PreH27 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH28 : ((Znth s before (0 : Int)) = (-1))) (PreH29 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH31 : (ForwardStar n m m hs ns ts ws comments)) (PreH32 : (ForwardStarRanges n m hs ns ts ws)) (PreH33 : (top ≠ (0 : Int))) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
  ** ((( &( "u" ) )) # Int |-> ((Znth (top - 1) ks (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "top" ) )) # Int |-> ((top - 1)))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
|--
  “ ((c1 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c1 + 1)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth (top - 1) ks (0 : Int)) cs (0 : Int)) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : ((0 : Int) <= top)) (PreH16 : (top <= n)) (PreH17 : ((0 : Int) <= c0)) (PreH18 : ((0 : Int) <= c1)) (PreH19 : ((c0 + c1) <= n)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (before)) = (n + 1))) (PreH22 : (((@Zlength Int) (ks)) = (n + 1))) (PreH23 : (ColourValues n before)) (PreH24 : (ParityRespected comments before)) (PreH25 : (ColouredClosed comments before)) (PreH26 : (MaxImpostersOn n comments before total)) (PreH27 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH28 : ((Znth s before (0 : Int)) = (-1))) (PreH29 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH31 : (ForwardStar n m m hs ns ts ws comments)) (PreH32 : (ForwardStarRanges n m hs ns ts ws)) (PreH33 : (top ≠ (0 : Int))) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
  ** ((( &( "u" ) )) # Int |-> ((Znth (top - 1) ks (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "top" ) )) # Int |-> ((top - 1)))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (((@Zlength Int) (comment_sources)) = m)) (PreH7 : (((@Zlength Int) (comment_targets)) = m)) (PreH8 : (((@Zlength Int) (comment_kinds)) = m)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= n)) (PreH14 : (1 <= u)) (PreH15 : (u <= n)) (PreH16 : ((Znth u cs (0 : Int)) = 1)) (PreH17 : ((0 : Int) <= top)) (PreH18 : (top <= n)) (PreH19 : ((0 : Int) <= c0)) (PreH20 : ((0 : Int) <= c1)) (PreH21 : ((c0 + c1) <= n)) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m))) (PreH24 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH25 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH27 : (((@Zlength Int) (before)) = (n + 1))) (PreH28 : (((@Zlength Int) (ks)) = (n + 1))) (PreH29 : (ColourValues n before)) (PreH30 : (ParityRespected comments before)) (PreH31 : (ColouredClosed comments before)) (PreH32 : (MaxImpostersOn n comments before total)) (PreH33 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH34 : ((Znth s before (0 : Int)) = (-1))) (PreH35 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH36 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH37 : (ForwardStar n m m hs ns ts ws comments)) (PreH38 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (((@Zlength Int) (comment_sources)) = m)) (PreH7 : (((@Zlength Int) (comment_targets)) = m)) (PreH8 : (((@Zlength Int) (comment_kinds)) = m)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= n)) (PreH14 : (1 <= u)) (PreH15 : (u <= n)) (PreH16 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH17 : ((0 : Int) <= top)) (PreH18 : (top <= n)) (PreH19 : ((0 : Int) <= c0)) (PreH20 : ((0 : Int) <= c1)) (PreH21 : ((c0 + c1) <= n)) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m))) (PreH24 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH25 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH27 : (((@Zlength Int) (before)) = (n + 1))) (PreH28 : (((@Zlength Int) (ks)) = (n + 1))) (PreH29 : (ColourValues n before)) (PreH30 : (ParityRespected comments before)) (PreH31 : (ColouredClosed comments before)) (PreH32 : (MaxImpostersOn n comments before total)) (PreH33 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH34 : ((Znth s before (0 : Int)) = (-1))) (PreH35 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH36 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH37 : (ForwardStar n m m hs ns ts ws comments)) (PreH38 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (((@Zlength Int) (comment_sources)) = m)) (PreH7 : (((@Zlength Int) (comment_targets)) = m)) (PreH8 : (((@Zlength Int) (comment_kinds)) = m)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= n)) (PreH14 : (1 <= u)) (PreH15 : (u <= n)) (PreH16 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH17 : ((0 : Int) <= top)) (PreH18 : (top <= n)) (PreH19 : ((0 : Int) <= c0)) (PreH20 : ((0 : Int) <= c1)) (PreH21 : ((c0 + c1) <= n)) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m))) (PreH24 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH25 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH27 : (((@Zlength Int) (before)) = (n + 1))) (PreH28 : (((@Zlength Int) (ks)) = (n + 1))) (PreH29 : (ColourValues n before)) (PreH30 : (ParityRespected comments before)) (PreH31 : (ColouredClosed comments before)) (PreH32 : (MaxImpostersOn n comments before total)) (PreH33 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH34 : ((Znth s before (0 : Int)) = (-1))) (PreH35 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH36 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH37 : (ForwardStar n m m hs ns ts ws comments)) (PreH38 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (((@Zlength Int) (comment_sources)) = m)) (PreH7 : (((@Zlength Int) (comment_targets)) = m)) (PreH8 : (((@Zlength Int) (comment_kinds)) = m)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= n)) (PreH14 : (1 <= u)) (PreH15 : (u <= n)) (PreH16 : ((Znth u cs (0 : Int)) = 1)) (PreH17 : ((0 : Int) <= top)) (PreH18 : (top <= n)) (PreH19 : ((0 : Int) <= c0)) (PreH20 : ((0 : Int) <= c1)) (PreH21 : ((c0 + c1) <= n)) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m))) (PreH24 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH25 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH27 : (((@Zlength Int) (before)) = (n + 1))) (PreH28 : (((@Zlength Int) (ks)) = (n + 1))) (PreH29 : (ColourValues n before)) (PreH30 : (ParityRespected comments before)) (PreH31 : (ColouredClosed comments before)) (PreH32 : (MaxImpostersOn n comments before total)) (PreH33 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH34 : ((Znth s before (0 : Int)) = (-1))) (PreH35 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH36 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH37 : (ForwardStar n m m hs ns ts ws comments)) (PreH38 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH18 : ((0 : Int) <= top)) (PreH19 : (top <= n)) (PreH20 : ((0 : Int) <= c0)) (PreH21 : ((0 : Int) <= c1)) (PreH22 : ((c0 + c1) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH26 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH28 : (((@Zlength Int) (before)) = (n + 1))) (PreH29 : (((@Zlength Int) (ks)) = (n + 1))) (PreH30 : (ColourValues n before)) (PreH31 : (ParityRespected comments before)) (PreH32 : (ColouredClosed comments before)) (PreH33 : (MaxImpostersOn n comments before total)) (PreH34 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH35 : ((Znth s before (0 : Int)) = (-1))) (PreH36 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH38 : (ForwardStar n m m hs ns ts ws comments)) (PreH39 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** ((( &( "want" ) )) # Int |-> ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))))
  ** (intArray.full «to» (2 * m) ts)
  ** ((( &( "v" ) )) # Int |-> ((Znth e ts (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs (0 : Int)) = 1)) (PreH18 : ((0 : Int) <= top)) (PreH19 : (top <= n)) (PreH20 : ((0 : Int) <= c0)) (PreH21 : ((0 : Int) <= c1)) (PreH22 : ((c0 + c1) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH26 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH28 : (((@Zlength Int) (before)) = (n + 1))) (PreH29 : (((@Zlength Int) (ks)) = (n + 1))) (PreH30 : (ColourValues n before)) (PreH31 : (ParityRespected comments before)) (PreH32 : (ColouredClosed comments before)) (PreH33 : (MaxImpostersOn n comments before total)) (PreH34 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH35 : ((Znth s before (0 : Int)) = (-1))) (PreH36 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH38 : (ForwardStar n m m hs ns ts ws comments)) (PreH39 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** ((( &( "want" ) )) # Int |-> ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))))
  ** (intArray.full «to» (2 * m) ts)
  ** ((( &( "v" ) )) # Int |-> ((Znth e ts (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH19 : ((0 : Int) <= top)) (PreH20 : (top <= n)) (PreH21 : ((0 : Int) <= c0)) (PreH22 : ((0 : Int) <= c1)) (PreH23 : ((c0 + c1) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m))) (PreH26 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH27 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH29 : (((@Zlength Int) (before)) = (n + 1))) (PreH30 : (((@Zlength Int) (ks)) = (n + 1))) (PreH31 : (ColourValues n before)) (PreH32 : (ParityRespected comments before)) (PreH33 : (ColouredClosed comments before)) (PreH34 : (MaxImpostersOn n comments before total)) (PreH35 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH36 : ((Znth s before (0 : Int)) = (-1))) (PreH37 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH39 : (ForwardStar n m m hs ns ts ws comments)) (PreH40 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full stack_ (n + 1) ((@replace_Znth Int) (top) ((Znth e ts (0 : Int))) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) ((Znth e ts (0 : Int))) ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) (cs)))
  ** (intArray.full wt (2 * m) ws)
  ** ((( &( "want" ) )) # Int |-> ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))))
  ** (intArray.full «to» (2 * m) ts)
  ** ((( &( "v" ) )) # Int |-> ((Znth e ts (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
|--
  “ ((top + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (top + 1)) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH19 : ((0 : Int) <= top)) (PreH20 : (top <= n)) (PreH21 : ((0 : Int) <= c0)) (PreH22 : ((0 : Int) <= c1)) (PreH23 : ((c0 + c1) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m))) (PreH26 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH27 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH29 : (((@Zlength Int) (before)) = (n + 1))) (PreH30 : (((@Zlength Int) (ks)) = (n + 1))) (PreH31 : (ColourValues n before)) (PreH32 : (ParityRespected comments before)) (PreH33 : (ColouredClosed comments before)) (PreH34 : (MaxImpostersOn n comments before total)) (PreH35 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH36 : ((Znth s before (0 : Int)) = (-1))) (PreH37 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH39 : (ForwardStar n m m hs ns ts ws comments)) (PreH40 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full stack_ (n + 1) ((@replace_Znth Int) (top) ((Znth e ts (0 : Int))) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) ((Znth e ts (0 : Int))) ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) (cs)))
  ** (intArray.full wt (2 * m) ws)
  ** ((( &( "want" ) )) # Int |-> ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))))
  ** (intArray.full «to» (2 * m) ts)
  ** ((( &( "v" ) )) # Int |-> ((Znth e ts (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs (0 : Int)) = 1)) (PreH19 : ((0 : Int) <= top)) (PreH20 : (top <= n)) (PreH21 : ((0 : Int) <= c0)) (PreH22 : ((0 : Int) <= c1)) (PreH23 : ((c0 + c1) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m))) (PreH26 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH27 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH29 : (((@Zlength Int) (before)) = (n + 1))) (PreH30 : (((@Zlength Int) (ks)) = (n + 1))) (PreH31 : (ColourValues n before)) (PreH32 : (ParityRespected comments before)) (PreH33 : (ColouredClosed comments before)) (PreH34 : (MaxImpostersOn n comments before total)) (PreH35 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH36 : ((Znth s before (0 : Int)) = (-1))) (PreH37 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH39 : (ForwardStar n m m hs ns ts ws comments)) (PreH40 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full stack_ (n + 1) ((@replace_Znth Int) (top) ((Znth e ts (0 : Int))) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) ((Znth e ts (0 : Int))) ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) (cs)))
  ** (intArray.full wt (2 * m) ws)
  ** ((( &( "want" ) )) # Int |-> ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))))
  ** (intArray.full «to» (2 * m) ts)
  ** ((( &( "v" ) )) # Int |-> ((Znth e ts (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
|--
  “ ((top + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (top + 1)) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs (0 : Int)) = 1)) (PreH19 : ((0 : Int) <= top)) (PreH20 : (top <= n)) (PreH21 : ((0 : Int) <= c0)) (PreH22 : ((0 : Int) <= c1)) (PreH23 : ((c0 + c1) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m))) (PreH26 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH27 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH29 : (((@Zlength Int) (before)) = (n + 1))) (PreH30 : (((@Zlength Int) (ks)) = (n + 1))) (PreH31 : (ColourValues n before)) (PreH32 : (ParityRespected comments before)) (PreH33 : (ColouredClosed comments before)) (PreH34 : (MaxImpostersOn n comments before total)) (PreH35 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH36 : ((Znth s before (0 : Int)) = (-1))) (PreH37 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH39 : (ForwardStar n m m hs ns ts ws comments)) (PreH40 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full stack_ (n + 1) ((@replace_Znth Int) (top) ((Znth e ts (0 : Int))) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) ((Znth e ts (0 : Int))) ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) (cs)))
  ** (intArray.full wt (2 * m) ws)
  ** ((( &( "want" ) )) # Int |-> ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))))
  ** (intArray.full «to» (2 * m) ts)
  ** ((( &( "v" ) )) # Int |-> ((Znth e ts (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) (u : Int) (v : Int) (want : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (1 <= s)) (PreH7 : (s <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= n)) (PreH12 : ((0 : Int) <= c0)) (PreH13 : ((0 : Int) <= c1)) (PreH14 : ((c0 + c1) <= n)) (PreH15 : ((0 : Int) <= e)) (PreH16 : (e < (2 * m))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : ((0 : Int) <= want)) (PreH22 : (want <= 1)) (PreH23 : (Spec n comments (-1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "want" ) )) # Int |-> (want))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) (u : Int) (v : Int) (want : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (1 <= s)) (PreH7 : (s <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= n)) (PreH12 : ((0 : Int) <= c0)) (PreH13 : ((0 : Int) <= c1)) (PreH14 : ((c0 + c1) <= n)) (PreH15 : ((0 : Int) <= e)) (PreH16 : (e < (2 * m))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : ((0 : Int) <= want)) (PreH22 : (want <= 1)) (PreH23 : (Spec n comments (-1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "want" ) )) # Int |-> (want))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((total + c1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + c1)) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "c0" ) )) # Int |-> (c0))
  ** ((( &( "c1" ) )) # Int |-> (c1))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((total + c0) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + c0)) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> ((total + c0)))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((s + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + 1)) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> ((total + c0)))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> ((total + c1)))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((s + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + 1)) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> ((total + c1)))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth s cs (0 : Int)) >= (0 : Int))) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1))) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments)) (PreH17 : (ForwardStarRanges n m hs ns ts ws)) (PreH18 : (ColourValues n cs)) (PreH19 : (ParityRespected comments cs)) (PreH20 : (ColouredClosed comments cs)) (PreH21 : (MaxImpostersOn n comments cs total)) (PreH22 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH23 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full color (n + 1) cs)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((s + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + 1)) ”

noncomputable def solver_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth s cs (0 : Int)) >= (0 : Int))) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1))) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments)) (PreH17 : (ForwardStarRanges n m hs ns ts ws)) (PreH18 : (ColourValues n cs)) (PreH19 : (ParityRespected comments cs)) (PreH20 : (ColouredClosed comments cs)) (PreH21 : (MaxImpostersOn n comments cs total)) (PreH22 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH23 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full color (n + 1) cs)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "comment_u" ) )) # Ptr |-> (comment_u))
  ** ((( &( "comment_v" ) )) # Ptr |-> (comment_v))
  ** ((( &( "comment_diff" ) )) # Ptr |-> (comment_diff))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "nxt" ) )) # Ptr |-> (nxt))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "wt" ) )) # Ptr |-> (wt))
  ** ((( &( "color" ) )) # Ptr |-> (color))
  ** ((( &( "stack_" ) )) # Ptr |-> (stack_))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (m <= 500000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))))) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (((@Zlength Int) (comment_sources)) = m)) (PreH7 : (((@Zlength Int) (comment_targets)) = m)) (PreH8 : (((@Zlength Int) (comment_kinds)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full_shape head (n + 1))
  ** (intArray.full_shape nxt (2 * m))
  ** (intArray.full_shape «to» (2 * m))
  ** (intArray.full_shape wt (2 * m))
  ** (intArray.full_shape color (n + 1))
  ** (intArray.full_shape stack_ (n + 1))
|--
  EX hs : (List Int), EX ns : (List Int), EX ts : (List Int), EX ws : (List Int), EX cs : (List Int), EX ks : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default)))))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (hs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ns)) = (2 * m)) ” &&
  “ (((@Zlength Int) (ts)) = (2 * m)) ” &&
  “ (((@Zlength Int) (ws)) = (2 * m)) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (HeadsInitialised hs 1) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (m <= 500000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))))) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (((@Zlength Int) (comment_sources)) = m)) (PreH7 : (((@Zlength Int) (comment_targets)) = m)) (PreH8 : (((@Zlength Int) (comment_kinds)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) ,
  (intArray.full_shape head (n + 1))
  ** (intArray.full_shape nxt (2 * m))
  ** (intArray.full_shape «to» (2 * m))
  ** (intArray.full_shape wt (2 * m))
  ** (intArray.full_shape color (n + 1))
  ** (intArray.full_shape stack_ (n + 1))
|--
  EX hs : (List Int), EX ns : (List Int), EX ts : (List Int), EX ws : (List Int), EX cs : (List Int), EX ks : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default)))))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (hs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ns)) = (2 * m)) ” &&
  “ (((@Zlength Int) (ts)) = (2 * m)) ” &&
  “ (((@Zlength Int) (ws)) = (2 * m)) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (HeadsInitialised hs 1) ”
  &&  (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  (intArray.full head (n + 1) ((@replace_Znth Int) (v) ((-1)) (hs)))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default)))))) ” &&
  “ (1 <= (v + 1)) ” &&
  “ ((v + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (hs_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ns_2)) = (2 * m)) ” &&
  “ (((@Zlength Int) (ts_2)) = (2 * m)) ” &&
  “ (((@Zlength Int) (ws_2)) = (2 * m)) ” &&
  “ (((@Zlength Int) (cs_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (HeadsInitialised hs_2 (v + 1)) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  TT && emp 
|--
  “ (HeadsInitialised ((@replace_Znth Int) (v) ((-1)) (hs)) (v + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (v) ((-1)) (hs)))) = (n + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  (HeadsInitialised ((@replace_Znth Int) (v) ((-1)) (hs)) (v + 1))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  (((@Zlength Int) (((@replace_Znth Int) (v) ((-1)) (hs)))) = (n + 1))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (((0 : Int) < m) -> (((((1 <= (Znth (0 : Int) comment_sources (0 : Int))) ∧ ((Znth (0 : Int) comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth (0 : Int) comment_targets (0 : Int)))) ∧ ((Znth (0 : Int) comment_targets (0 : Int)) <= n)) ∧ (((Znth (0 : Int) comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth (0 : Int) comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m (0 : Int) hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n (0 : Int) hs_2 ns_2 ts_2 ws_2) ” &&
  “ (((@Zlength Int) (cs_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  TT && emp 
|--
  “ (ForwardStarRanges n (0 : Int) hs ns ts ws) ” &&
  “ (ForwardStar n m (0 : Int) hs ns ts ws comments) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  (ForwardStarRanges n (0 : Int) hs ns ts ws)

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  (ForwardStar n m (0 : Int) hs ns ts ws comments)

noncomputable def solver_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_targets (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth (Znth i comment_targets (0 : Int)) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (((i + 1) < m) -> (((((1 <= (Znth (i + 1) comment_sources (0 : Int))) ∧ ((Znth (i + 1) comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth (i + 1) comment_targets (0 : Int)))) ∧ ((Znth (i + 1) comment_targets (0 : Int)) <= n)) ∧ (((Znth (i + 1) comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth (i + 1) comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m (i + 1) hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n (i + 1) hs_2 ns_2 ts_2 ws_2) ” &&
  “ (((@Zlength Int) (cs_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  TT && emp 
|--
  “ (ForwardStarRanges n (i + 1) ((@replace_Znth Int) ((Znth i comment_targets (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth (Znth i comment_targets (0 : Int)) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws))))) ” &&
  “ (ForwardStar n m (i + 1) ((@replace_Znth Int) ((Znth i comment_targets (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth (Znth i comment_targets (0 : Int)) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))) comments) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (ForwardStarRanges n (i + 1) ((@replace_Znth Int) ((Znth i comment_targets (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth (Znth i comment_targets (0 : Int)) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))))

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (ForwardStar n m (i + 1) ((@replace_Znth Int) ((Znth i comment_targets (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth (Znth i comment_targets (0 : Int)) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))) comments)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ” &&
  “ (((@Zlength Int) (cs_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColoursInitialised cs_2 1) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  TT && emp 
|--
  “ (ColoursInitialised cs 1) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (ColoursInitialised cs 1)

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (ForwardStarRanges n m hs ns ts ws)

noncomputable def solver_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (ForwardStar n m m hs ns ts ws comments)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  (intArray.full color (n + 1) ((@replace_Znth Int) (v) ((-1)) (cs)))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= (v + 1)) ” &&
  “ ((v + 1) <= (n + 1)) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ” &&
  “ (((@Zlength Int) (cs_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColoursInitialised cs_2 (v + 1)) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  TT && emp 
|--
  “ (ColoursInitialised ((@replace_Znth Int) (v) ((-1)) (cs)) (v + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (v) ((-1)) (cs)))) = (n + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  (ColoursInitialised ((@replace_Znth Int) (v) ((-1)) (cs)) (v + 1))

noncomputable def solver_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  (((@Zlength Int) (((@replace_Znth Int) (v) ((-1)) (cs)))) = (n + 1))

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ” &&
  “ (ColourValues n cs_2) ” &&
  “ (ParityRespected comments cs_2) ” &&
  “ (ColouredClosed comments cs_2) ” &&
  “ (MaxImpostersOn n comments cs_2 (0 : Int)) ” &&
  “ forall (v_2 : Int), (((1 <= v_2) ∧ (v_2 < 1)) -> ((Znth v_2 cs_2 (0 : Int)) ≠ (-1))) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  TT && emp 
|--
  “ forall (v_2 : Int), (((1 <= v_2) ∧ (v_2 < 1)) -> ((Znth v_2 cs (0 : Int)) ≠ (-1))) ” &&
  “ (MaxImpostersOn n comments cs (0 : Int)) ” &&
  “ (ColouredClosed comments cs) ” &&
  “ (ParityRespected comments cs) ” &&
  “ (ColourValues n cs) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  forall (v_2 : Int), (((1 <= v_2) ∧ (v_2 < 1)) -> ((Znth v_2 cs (0 : Int)) ≠ (-1)))

noncomputable def solver_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  (MaxImpostersOn n comments cs (0 : Int))

noncomputable def solver_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  (ColouredClosed comments cs)

noncomputable def solver_entail_wit_7_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  (ParityRespected comments cs)

noncomputable def solver_entail_wit_7_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  (ColourValues n cs)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth s cs (0 : Int)) < (0 : Int))) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1))) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments)) (PreH17 : (ForwardStarRanges n m hs ns ts ws)) (PreH18 : (ColourValues n cs)) (PreH19 : (ParityRespected comments cs)) (PreH20 : (ColouredClosed comments cs)) (PreH21 : (MaxImpostersOn n comments cs total)) (PreH22 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH23 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full stack_ (n + 1) ((@replace_Znth Int) ((0 : Int)) (s) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) (s) ((0 : Int)) (cs)))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((0 : Int) + (0 : Int)) <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((0 : Int) + 1))) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentFrontierStrong n comments before cs_2 finished ((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (ks_2)) (0 : Int) (0 : Int)) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth s cs (0 : Int)) < (0 : Int))) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1))) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments)) (PreH17 : (ForwardStarRanges n m hs ns ts ws)) (PreH18 : (ColourValues n cs)) (PreH19 : (ParityRespected comments cs)) (PreH20 : (ColouredClosed comments cs)) (PreH21 : (MaxImpostersOn n comments cs total)) (PreH22 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH23 : (((@Zlength Int) (ks)) = (n + 1))) ,
  TT && emp 
|--
  EX before : (List Int), EX finished : (List Int),
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((0 : Int) + (0 : Int)) <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((0 : Int) + 1))) -> ((1 <= (Znth j ((@replace_Znth Int) ((0 : Int)) (s) (ks)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) ((0 : Int)) (s) (ks)) (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((0 : Int)) (s) (ks)))) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s ((@replace_Znth Int) (s) ((0 : Int)) (cs)) (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentFrontierStrong n comments before ((@replace_Znth Int) (s) ((0 : Int)) (cs)) finished ((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (((@replace_Znth Int) ((0 : Int)) (s) (ks)))) (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth (top - 1) ks (0 : Int)) cs (0 : Int)) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : ((0 : Int) <= top)) (PreH16 : (top <= n)) (PreH17 : ((0 : Int) <= c0)) (PreH18 : ((0 : Int) <= c1)) (PreH19 : ((c0 + c1) <= n)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (before)) = (n + 1))) (PreH22 : (((@Zlength Int) (ks)) = (n + 1))) (PreH23 : (ColourValues n before)) (PreH24 : (ParityRespected comments before)) (PreH25 : (ColouredClosed comments before)) (PreH26 : (MaxImpostersOn n comments before total)) (PreH27 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH28 : ((Znth s before (0 : Int)) = (-1))) (PreH29 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH31 : (ForwardStar n m m hs ns ts ws comments)) (PreH32 : (ForwardStarRanges n m hs ns ts ws)) (PreH33 : (top ≠ (0 : Int))) ,
  (intArray.full head (n + 1) hs)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
|--
  (EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= (Znth (top - 1) ks (0 : Int))) ” &&
  “ ((Znth (top - 1) ks (0 : Int)) <= n) ” &&
  “ ((Znth (Znth (top - 1) ks (0 : Int)) cs_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= (top - 1)) ” &&
  “ ((top - 1) <= n) ” &&
  “ ((0 : Int) <= (c0 + 1)) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ (((c0 + 1) + c1) <= n) ” &&
  “ ((-1) <= (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int))) ” &&
  “ ((Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) < (2 * m)) ” &&
  “ (((Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ≠ (-1)) -> (((((1 <= (Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ts_2 (0 : Int))) ∧ ((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ts_2 (0 : Int)) <= n)) ∧ (((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ws_2 (0 : Int)) = (0 : Int)) ∨ ((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ws_2 (0 : Int)) = 1))) ∧ ((-1) <= (Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ns_2 (0 : Int)))) ∧ ((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ns_2 (0 : Int)) < (2 * m)))) ” &&
  “ ((((Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ts_2 (0 : Int)) cs_2 (0 : Int)) < (0 : Int))) -> ((top - 1) < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (top - 1))) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Int) ((0 : Int)) ((top - 1)) (ks_2)) (Znth (top - 1) ks (0 : Int)) (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) (c0 + 1) c1) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2))
  ||
  (EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= (Znth (top - 1) ks (0 : Int))) ” &&
  “ ((Znth (top - 1) ks (0 : Int)) <= n) ” &&
  “ ((Znth (Znth (top - 1) ks (0 : Int)) cs_2 (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= (top - 1)) ” &&
  “ ((top - 1) <= n) ” &&
  “ ((0 : Int) <= (c0 + 1)) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ (((c0 + 1) + c1) <= n) ” &&
  “ ((-1) <= (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int))) ” &&
  “ ((Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) < (2 * m)) ” &&
  “ (((Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ≠ (-1)) -> (((((1 <= (Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ts_2 (0 : Int))) ∧ ((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ts_2 (0 : Int)) <= n)) ∧ (((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ws_2 (0 : Int)) = (0 : Int)) ∨ ((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ws_2 (0 : Int)) = 1))) ∧ ((-1) <= (Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ns_2 (0 : Int)))) ∧ ((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ns_2 (0 : Int)) < (2 * m)))) ” &&
  “ ((((Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ts_2 (0 : Int)) cs_2 (0 : Int)) < (0 : Int))) -> ((top - 1) < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (top - 1))) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Int) ((0 : Int)) ((top - 1)) (ks_2)) (Znth (top - 1) ks (0 : Int)) (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) (c0 + 1) c1) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2))

noncomputable def solver_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth (top - 1) ks (0 : Int)) cs (0 : Int)) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : ((0 : Int) <= top)) (PreH16 : (top <= n)) (PreH17 : ((0 : Int) <= c0)) (PreH18 : ((0 : Int) <= c1)) (PreH19 : ((c0 + c1) <= n)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (before)) = (n + 1))) (PreH22 : (((@Zlength Int) (ks)) = (n + 1))) (PreH23 : (ColourValues n before)) (PreH24 : (ParityRespected comments before)) (PreH25 : (ColouredClosed comments before)) (PreH26 : (MaxImpostersOn n comments before total)) (PreH27 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH28 : ((Znth s before (0 : Int)) = (-1))) (PreH29 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH31 : (ForwardStar n m m hs ns ts ws comments)) (PreH32 : (ForwardStarRanges n m hs ns ts ws)) (PreH33 : (top ≠ (0 : Int))) ,
  (intArray.full head (n + 1) hs)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
|--
  (EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= (Znth (top - 1) ks (0 : Int))) ” &&
  “ ((Znth (top - 1) ks (0 : Int)) <= n) ” &&
  “ ((Znth (Znth (top - 1) ks (0 : Int)) cs_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= (top - 1)) ” &&
  “ ((top - 1) <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= (c1 + 1)) ” &&
  “ ((c0 + (c1 + 1)) <= n) ” &&
  “ ((-1) <= (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int))) ” &&
  “ ((Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) < (2 * m)) ” &&
  “ (((Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ≠ (-1)) -> (((((1 <= (Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ts_2 (0 : Int))) ∧ ((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ts_2 (0 : Int)) <= n)) ∧ (((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ws_2 (0 : Int)) = (0 : Int)) ∨ ((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ws_2 (0 : Int)) = 1))) ∧ ((-1) <= (Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ns_2 (0 : Int)))) ∧ ((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ns_2 (0 : Int)) < (2 * m)))) ” &&
  “ ((((Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ts_2 (0 : Int)) cs_2 (0 : Int)) < (0 : Int))) -> ((top - 1) < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (top - 1))) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Int) ((0 : Int)) ((top - 1)) (ks_2)) (Znth (top - 1) ks (0 : Int)) (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) c0 (c1 + 1)) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2))
  ||
  (EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= (Znth (top - 1) ks (0 : Int))) ” &&
  “ ((Znth (top - 1) ks (0 : Int)) <= n) ” &&
  “ ((Znth (Znth (top - 1) ks (0 : Int)) cs_2 (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= (top - 1)) ” &&
  “ ((top - 1) <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= (c1 + 1)) ” &&
  “ ((c0 + (c1 + 1)) <= n) ” &&
  “ ((-1) <= (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int))) ” &&
  “ ((Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) < (2 * m)) ” &&
  “ (((Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ≠ (-1)) -> (((((1 <= (Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ts_2 (0 : Int))) ∧ ((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ts_2 (0 : Int)) <= n)) ∧ (((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ws_2 (0 : Int)) = (0 : Int)) ∨ ((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ws_2 (0 : Int)) = 1))) ∧ ((-1) <= (Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ns_2 (0 : Int)))) ∧ ((Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ns_2 (0 : Int)) < (2 * m)))) ” &&
  “ ((((Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) ts_2 (0 : Int)) cs_2 (0 : Int)) < (0 : Int))) -> ((top - 1) < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (top - 1))) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Int) ((0 : Int)) ((top - 1)) (ks_2)) (Znth (top - 1) ks (0 : Int)) (Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int)) c0 (c1 + 1)) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2))

noncomputable def solver_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) ≠ (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))))) (PreH2 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH3 : (e ≠ (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH9 : (((@Zlength Int) (comment_sources)) = m)) (PreH10 : (((@Zlength Int) (comment_targets)) = m)) (PreH11 : (((@Zlength Int) (comment_kinds)) = m)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH20 : ((0 : Int) <= top)) (PreH21 : (top <= n)) (PreH22 : ((0 : Int) <= c0)) (PreH23 : ((0 : Int) <= c1)) (PreH24 : ((c0 + c1) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m))) (PreH27 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH28 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH30 : (((@Zlength Int) (before)) = (n + 1))) (PreH31 : (((@Zlength Int) (ks)) = (n + 1))) (PreH32 : (ColourValues n before)) (PreH33 : (ParityRespected comments before)) (PreH34 : (ColouredClosed comments before)) (PreH35 : (MaxImpostersOn n comments before total)) (PreH36 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH37 : ((Znth s before (0 : Int)) = (-1))) (PreH38 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH40 : (ForwardStar n m m hs ns ts ws comments)) (PreH41 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((0 : Int) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ (1 <= (Znth e ts (0 : Int))) ” &&
  “ ((Znth e ts (0 : Int)) <= n) ” &&
  “ ((0 : Int) <= (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) ” &&
  “ ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))) <= 1) ” &&
  “ (Spec n comments (-1)) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) ≠ (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))))) (PreH2 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH3 : (e ≠ (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH9 : (((@Zlength Int) (comment_sources)) = m)) (PreH10 : (((@Zlength Int) (comment_targets)) = m)) (PreH11 : (((@Zlength Int) (comment_kinds)) = m)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH20 : ((0 : Int) <= top)) (PreH21 : (top <= n)) (PreH22 : ((0 : Int) <= c0)) (PreH23 : ((0 : Int) <= c1)) (PreH24 : ((c0 + c1) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m))) (PreH27 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH28 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH30 : (((@Zlength Int) (before)) = (n + 1))) (PreH31 : (((@Zlength Int) (ks)) = (n + 1))) (PreH32 : (ColourValues n before)) (PreH33 : (ParityRespected comments before)) (PreH34 : (ColouredClosed comments before)) (PreH35 : (MaxImpostersOn n comments before total)) (PreH36 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH37 : ((Znth s before (0 : Int)) = (-1))) (PreH38 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH40 : (ForwardStar n m m hs ns ts ws comments)) (PreH41 : (ForwardStarRanges n m hs ns ts ws)) ,
  TT && emp 
|--
  “ (Spec n comments (-1)) ” &&
  “ ((Z.lxor (0 : Int) (Znth e ws (0 : Int))) <= 1) ” &&
  “ ((0 : Int) <= (Z.lxor (0 : Int) (Znth e ws (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) ≠ (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))))) (PreH2 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH3 : (e ≠ (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH9 : (((@Zlength Int) (comment_sources)) = m)) (PreH10 : (((@Zlength Int) (comment_targets)) = m)) (PreH11 : (((@Zlength Int) (comment_kinds)) = m)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH20 : ((0 : Int) <= top)) (PreH21 : (top <= n)) (PreH22 : ((0 : Int) <= c0)) (PreH23 : ((0 : Int) <= c1)) (PreH24 : ((c0 + c1) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m))) (PreH27 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH28 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH30 : (((@Zlength Int) (before)) = (n + 1))) (PreH31 : (((@Zlength Int) (ks)) = (n + 1))) (PreH32 : (ColourValues n before)) (PreH33 : (ParityRespected comments before)) (PreH34 : (ColouredClosed comments before)) (PreH35 : (MaxImpostersOn n comments before total)) (PreH36 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH37 : ((Znth s before (0 : Int)) = (-1))) (PreH38 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH40 : (ForwardStar n m m hs ns ts ws comments)) (PreH41 : (ForwardStarRanges n m hs ns ts ws)) ,
  (Spec n comments (-1))

noncomputable def solver_entail_wit_10_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) ≠ (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))))) (PreH2 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH3 : (e ≠ (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH9 : (((@Zlength Int) (comment_sources)) = m)) (PreH10 : (((@Zlength Int) (comment_targets)) = m)) (PreH11 : (((@Zlength Int) (comment_kinds)) = m)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH20 : ((0 : Int) <= top)) (PreH21 : (top <= n)) (PreH22 : ((0 : Int) <= c0)) (PreH23 : ((0 : Int) <= c1)) (PreH24 : ((c0 + c1) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m))) (PreH27 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH28 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH30 : (((@Zlength Int) (before)) = (n + 1))) (PreH31 : (((@Zlength Int) (ks)) = (n + 1))) (PreH32 : (ColourValues n before)) (PreH33 : (ParityRespected comments before)) (PreH34 : (ColouredClosed comments before)) (PreH35 : (MaxImpostersOn n comments before total)) (PreH36 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH37 : ((Znth s before (0 : Int)) = (-1))) (PreH38 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH40 : (ForwardStar n m m hs ns ts ws comments)) (PreH41 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((Z.lxor (0 : Int) (Znth e ws (0 : Int))) <= 1)

noncomputable def solver_entail_wit_10_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) ≠ (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))))) (PreH2 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH3 : (e ≠ (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH9 : (((@Zlength Int) (comment_sources)) = m)) (PreH10 : (((@Zlength Int) (comment_targets)) = m)) (PreH11 : (((@Zlength Int) (comment_kinds)) = m)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH20 : ((0 : Int) <= top)) (PreH21 : (top <= n)) (PreH22 : ((0 : Int) <= c0)) (PreH23 : ((0 : Int) <= c1)) (PreH24 : ((c0 + c1) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m))) (PreH27 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH28 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH30 : (((@Zlength Int) (before)) = (n + 1))) (PreH31 : (((@Zlength Int) (ks)) = (n + 1))) (PreH32 : (ColourValues n before)) (PreH33 : (ParityRespected comments before)) (PreH34 : (ColouredClosed comments before)) (PreH35 : (MaxImpostersOn n comments before total)) (PreH36 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH37 : ((Znth s before (0 : Int)) = (-1))) (PreH38 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH40 : (ForwardStar n m m hs ns ts ws comments)) (PreH41 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((0 : Int) <= (Z.lxor (0 : Int) (Znth e ws (0 : Int))))

noncomputable def solver_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) ≠ (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))))) (PreH2 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH3 : (e ≠ (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH9 : (((@Zlength Int) (comment_sources)) = m)) (PreH10 : (((@Zlength Int) (comment_targets)) = m)) (PreH11 : (((@Zlength Int) (comment_kinds)) = m)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs (0 : Int)) = 1)) (PreH20 : ((0 : Int) <= top)) (PreH21 : (top <= n)) (PreH22 : ((0 : Int) <= c0)) (PreH23 : ((0 : Int) <= c1)) (PreH24 : ((c0 + c1) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m))) (PreH27 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH28 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH30 : (((@Zlength Int) (before)) = (n + 1))) (PreH31 : (((@Zlength Int) (ks)) = (n + 1))) (PreH32 : (ColourValues n before)) (PreH33 : (ParityRespected comments before)) (PreH34 : (ColouredClosed comments before)) (PreH35 : (MaxImpostersOn n comments before total)) (PreH36 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH37 : ((Znth s before (0 : Int)) = (-1))) (PreH38 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH40 : (ForwardStar n m m hs ns ts ws comments)) (PreH41 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((0 : Int) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ (1 <= (Znth e ts (0 : Int))) ” &&
  “ ((Znth e ts (0 : Int)) <= n) ” &&
  “ ((0 : Int) <= (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) ” &&
  “ ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))) <= 1) ” &&
  “ (Spec n comments (-1)) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) ≠ (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))))) (PreH2 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH3 : (e ≠ (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH9 : (((@Zlength Int) (comment_sources)) = m)) (PreH10 : (((@Zlength Int) (comment_targets)) = m)) (PreH11 : (((@Zlength Int) (comment_kinds)) = m)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs (0 : Int)) = 1)) (PreH20 : ((0 : Int) <= top)) (PreH21 : (top <= n)) (PreH22 : ((0 : Int) <= c0)) (PreH23 : ((0 : Int) <= c1)) (PreH24 : ((c0 + c1) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m))) (PreH27 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH28 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH30 : (((@Zlength Int) (before)) = (n + 1))) (PreH31 : (((@Zlength Int) (ks)) = (n + 1))) (PreH32 : (ColourValues n before)) (PreH33 : (ParityRespected comments before)) (PreH34 : (ColouredClosed comments before)) (PreH35 : (MaxImpostersOn n comments before total)) (PreH36 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH37 : ((Znth s before (0 : Int)) = (-1))) (PreH38 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH40 : (ForwardStar n m m hs ns ts ws comments)) (PreH41 : (ForwardStarRanges n m hs ns ts ws)) ,
  TT && emp 
|--
  “ (Spec n comments (-1)) ” &&
  “ ((Z.lxor 1 (Znth e ws (0 : Int))) <= 1) ” &&
  “ ((0 : Int) <= (Z.lxor 1 (Znth e ws (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) ≠ (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))))) (PreH2 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH3 : (e ≠ (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH9 : (((@Zlength Int) (comment_sources)) = m)) (PreH10 : (((@Zlength Int) (comment_targets)) = m)) (PreH11 : (((@Zlength Int) (comment_kinds)) = m)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs (0 : Int)) = 1)) (PreH20 : ((0 : Int) <= top)) (PreH21 : (top <= n)) (PreH22 : ((0 : Int) <= c0)) (PreH23 : ((0 : Int) <= c1)) (PreH24 : ((c0 + c1) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m))) (PreH27 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH28 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH30 : (((@Zlength Int) (before)) = (n + 1))) (PreH31 : (((@Zlength Int) (ks)) = (n + 1))) (PreH32 : (ColourValues n before)) (PreH33 : (ParityRespected comments before)) (PreH34 : (ColouredClosed comments before)) (PreH35 : (MaxImpostersOn n comments before total)) (PreH36 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH37 : ((Znth s before (0 : Int)) = (-1))) (PreH38 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH40 : (ForwardStar n m m hs ns ts ws comments)) (PreH41 : (ForwardStarRanges n m hs ns ts ws)) ,
  (Spec n comments (-1))

noncomputable def solver_entail_wit_10_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) ≠ (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))))) (PreH2 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH3 : (e ≠ (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH9 : (((@Zlength Int) (comment_sources)) = m)) (PreH10 : (((@Zlength Int) (comment_targets)) = m)) (PreH11 : (((@Zlength Int) (comment_kinds)) = m)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs (0 : Int)) = 1)) (PreH20 : ((0 : Int) <= top)) (PreH21 : (top <= n)) (PreH22 : ((0 : Int) <= c0)) (PreH23 : ((0 : Int) <= c1)) (PreH24 : ((c0 + c1) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m))) (PreH27 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH28 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH30 : (((@Zlength Int) (before)) = (n + 1))) (PreH31 : (((@Zlength Int) (ks)) = (n + 1))) (PreH32 : (ColourValues n before)) (PreH33 : (ParityRespected comments before)) (PreH34 : (ColouredClosed comments before)) (PreH35 : (MaxImpostersOn n comments before total)) (PreH36 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH37 : ((Znth s before (0 : Int)) = (-1))) (PreH38 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH40 : (ForwardStar n m m hs ns ts ws comments)) (PreH41 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((Z.lxor 1 (Znth e ws (0 : Int))) <= 1)

noncomputable def solver_entail_wit_10_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) ≠ (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))))) (PreH2 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH3 : (e ≠ (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH9 : (((@Zlength Int) (comment_sources)) = m)) (PreH10 : (((@Zlength Int) (comment_targets)) = m)) (PreH11 : (((@Zlength Int) (comment_kinds)) = m)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs (0 : Int)) = 1)) (PreH20 : ((0 : Int) <= top)) (PreH21 : (top <= n)) (PreH22 : ((0 : Int) <= c0)) (PreH23 : ((0 : Int) <= c1)) (PreH24 : ((c0 + c1) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m))) (PreH27 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH28 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH30 : (((@Zlength Int) (before)) = (n + 1))) (PreH31 : (((@Zlength Int) (ks)) = (n + 1))) (PreH32 : (ColourValues n before)) (PreH33 : (ParityRespected comments before)) (PreH34 : (ColouredClosed comments before)) (PreH35 : (MaxImpostersOn n comments before total)) (PreH36 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH37 : ((Znth s before (0 : Int)) = (-1))) (PreH38 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH40 : (ForwardStar n m m hs ns ts ws comments)) (PreH41 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((0 : Int) <= (Z.lxor 1 (Znth e ws (0 : Int))))

noncomputable def solver_entail_wit_11_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH19 : ((0 : Int) <= top)) (PreH20 : (top <= n)) (PreH21 : ((0 : Int) <= c0)) (PreH22 : ((0 : Int) <= c1)) (PreH23 : ((c0 + c1) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m))) (PreH26 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH27 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH29 : (((@Zlength Int) (before)) = (n + 1))) (PreH30 : (((@Zlength Int) (ks)) = (n + 1))) (PreH31 : (ColourValues n before)) (PreH32 : (ParityRespected comments before)) (PreH33 : (ColouredClosed comments before)) (PreH34 : (MaxImpostersOn n comments before total)) (PreH35 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH36 : ((Znth s before (0 : Int)) = (-1))) (PreH37 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH39 : (ForwardStar n m m hs ns ts ws comments)) (PreH40 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ((@replace_Znth Int) (top) ((Znth e ts (0 : Int))) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) ((Znth e ts (0 : Int))) ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) (cs)))
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
|--
  (EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= (top + 1)) ” &&
  “ ((top + 1) <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= (Znth e ns (0 : Int))) ” &&
  “ ((Znth e ns (0 : Int)) < (2 * m)) ” &&
  “ (((Znth e ns (0 : Int)) ≠ (-1)) -> (((((1 <= (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int))) ∧ ((Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) <= n)) ∧ (((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = (0 : Int)) ∨ ((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = 1))) ∧ ((-1) <= (Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)))) ∧ ((Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)) < (2 * m)))) ” &&
  “ ((((Znth e ns (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) cs_2 (0 : Int)) < (0 : Int))) -> ((top + 1) < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (top + 1))) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Int) ((0 : Int)) ((top + 1)) (ks_2)) u (Znth e ns (0 : Int)) c0 c1) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2))
  ||
  (EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs_2 (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= (top + 1)) ” &&
  “ ((top + 1) <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= (Znth e ns (0 : Int))) ” &&
  “ ((Znth e ns (0 : Int)) < (2 * m)) ” &&
  “ (((Znth e ns (0 : Int)) ≠ (-1)) -> (((((1 <= (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int))) ∧ ((Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) <= n)) ∧ (((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = (0 : Int)) ∨ ((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = 1))) ∧ ((-1) <= (Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)))) ∧ ((Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)) < (2 * m)))) ” &&
  “ ((((Znth e ns (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) cs_2 (0 : Int)) < (0 : Int))) -> ((top + 1) < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (top + 1))) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Int) ((0 : Int)) ((top + 1)) (ks_2)) u (Znth e ns (0 : Int)) c0 c1) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2))

noncomputable def solver_entail_wit_11_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs (0 : Int)) = 1)) (PreH19 : ((0 : Int) <= top)) (PreH20 : (top <= n)) (PreH21 : ((0 : Int) <= c0)) (PreH22 : ((0 : Int) <= c1)) (PreH23 : ((c0 + c1) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m))) (PreH26 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH27 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH29 : (((@Zlength Int) (before)) = (n + 1))) (PreH30 : (((@Zlength Int) (ks)) = (n + 1))) (PreH31 : (ColourValues n before)) (PreH32 : (ParityRespected comments before)) (PreH33 : (ColouredClosed comments before)) (PreH34 : (MaxImpostersOn n comments before total)) (PreH35 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH36 : ((Znth s before (0 : Int)) = (-1))) (PreH37 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH39 : (ForwardStar n m m hs ns ts ws comments)) (PreH40 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ((@replace_Znth Int) (top) ((Znth e ts (0 : Int))) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) ((Znth e ts (0 : Int))) ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) (cs)))
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
|--
  (EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= (top + 1)) ” &&
  “ ((top + 1) <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= (Znth e ns (0 : Int))) ” &&
  “ ((Znth e ns (0 : Int)) < (2 * m)) ” &&
  “ (((Znth e ns (0 : Int)) ≠ (-1)) -> (((((1 <= (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int))) ∧ ((Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) <= n)) ∧ (((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = (0 : Int)) ∨ ((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = 1))) ∧ ((-1) <= (Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)))) ∧ ((Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)) < (2 * m)))) ” &&
  “ ((((Znth e ns (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) cs_2 (0 : Int)) < (0 : Int))) -> ((top + 1) < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (top + 1))) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Int) ((0 : Int)) ((top + 1)) (ks_2)) u (Znth e ns (0 : Int)) c0 c1) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2))
  ||
  (EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs_2 (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= (top + 1)) ” &&
  “ ((top + 1) <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= (Znth e ns (0 : Int))) ” &&
  “ ((Znth e ns (0 : Int)) < (2 * m)) ” &&
  “ (((Znth e ns (0 : Int)) ≠ (-1)) -> (((((1 <= (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int))) ∧ ((Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) <= n)) ∧ (((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = (0 : Int)) ∨ ((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = 1))) ∧ ((-1) <= (Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)))) ∧ ((Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)) < (2 * m)))) ” &&
  “ ((((Znth e ns (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) cs_2 (0 : Int)) < (0 : Int))) -> ((top + 1) < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (top + 1))) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Int) ((0 : Int)) ((top + 1)) (ks_2)) u (Znth e ns (0 : Int)) c0 c1) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2))

noncomputable def solver_entail_wit_11_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) = (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))))) (PreH2 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH3 : (e ≠ (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH9 : (((@Zlength Int) (comment_sources)) = m)) (PreH10 : (((@Zlength Int) (comment_targets)) = m)) (PreH11 : (((@Zlength Int) (comment_kinds)) = m)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH20 : ((0 : Int) <= top)) (PreH21 : (top <= n)) (PreH22 : ((0 : Int) <= c0)) (PreH23 : ((0 : Int) <= c1)) (PreH24 : ((c0 + c1) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m))) (PreH27 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH28 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH30 : (((@Zlength Int) (before)) = (n + 1))) (PreH31 : (((@Zlength Int) (ks)) = (n + 1))) (PreH32 : (ColourValues n before)) (PreH33 : (ParityRespected comments before)) (PreH34 : (ColouredClosed comments before)) (PreH35 : (MaxImpostersOn n comments before total)) (PreH36 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH37 : ((Znth s before (0 : Int)) = (-1))) (PreH38 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH40 : (ForwardStar n m m hs ns ts ws comments)) (PreH41 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full nxt (2 * m) ns)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  (EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= (Znth e ns (0 : Int))) ” &&
  “ ((Znth e ns (0 : Int)) < (2 * m)) ” &&
  “ (((Znth e ns (0 : Int)) ≠ (-1)) -> (((((1 <= (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int))) ∧ ((Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) <= n)) ∧ (((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = (0 : Int)) ∨ ((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = 1))) ∧ ((-1) <= (Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)))) ∧ ((Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)) < (2 * m)))) ” &&
  “ ((((Znth e ns (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) cs_2 (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Int) ((0 : Int)) (top) (ks_2)) u (Znth e ns (0 : Int)) c0 c1) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2))
  ||
  (EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs_2 (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= (Znth e ns (0 : Int))) ” &&
  “ ((Znth e ns (0 : Int)) < (2 * m)) ” &&
  “ (((Znth e ns (0 : Int)) ≠ (-1)) -> (((((1 <= (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int))) ∧ ((Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) <= n)) ∧ (((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = (0 : Int)) ∨ ((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = 1))) ∧ ((-1) <= (Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)))) ∧ ((Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)) < (2 * m)))) ” &&
  “ ((((Znth e ns (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) cs_2 (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Int) ((0 : Int)) (top) (ks_2)) u (Znth e ns (0 : Int)) c0 c1) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2))

noncomputable def solver_entail_wit_11_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) = (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))))) (PreH2 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH3 : (e ≠ (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH9 : (((@Zlength Int) (comment_sources)) = m)) (PreH10 : (((@Zlength Int) (comment_targets)) = m)) (PreH11 : (((@Zlength Int) (comment_kinds)) = m)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs (0 : Int)) = 1)) (PreH20 : ((0 : Int) <= top)) (PreH21 : (top <= n)) (PreH22 : ((0 : Int) <= c0)) (PreH23 : ((0 : Int) <= c1)) (PreH24 : ((c0 + c1) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m))) (PreH27 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH28 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH30 : (((@Zlength Int) (before)) = (n + 1))) (PreH31 : (((@Zlength Int) (ks)) = (n + 1))) (PreH32 : (ColourValues n before)) (PreH33 : (ParityRespected comments before)) (PreH34 : (ColouredClosed comments before)) (PreH35 : (MaxImpostersOn n comments before total)) (PreH36 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH37 : ((Znth s before (0 : Int)) = (-1))) (PreH38 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH40 : (ForwardStar n m m hs ns ts ws comments)) (PreH41 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full nxt (2 * m) ns)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  (EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs_2 (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= (Znth e ns (0 : Int))) ” &&
  “ ((Znth e ns (0 : Int)) < (2 * m)) ” &&
  “ (((Znth e ns (0 : Int)) ≠ (-1)) -> (((((1 <= (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int))) ∧ ((Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) <= n)) ∧ (((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = (0 : Int)) ∨ ((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = 1))) ∧ ((-1) <= (Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)))) ∧ ((Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)) < (2 * m)))) ” &&
  “ ((((Znth e ns (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) cs_2 (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Int) ((0 : Int)) (top) (ks_2)) u (Znth e ns (0 : Int)) c0 c1) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2))
  ||
  (EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs_2 (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= (Znth e ns (0 : Int))) ” &&
  “ ((Znth e ns (0 : Int)) < (2 * m)) ” &&
  “ (((Znth e ns (0 : Int)) ≠ (-1)) -> (((((1 <= (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int))) ∧ ((Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) <= n)) ∧ (((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = (0 : Int)) ∨ ((Znth (Znth e ns (0 : Int)) ws_2 (0 : Int)) = 1))) ∧ ((-1) <= (Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)))) ∧ ((Znth (Znth e ns (0 : Int)) ns_2 (0 : Int)) < (2 * m)))) ” &&
  “ ((((Znth e ns (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e ns (0 : Int)) ts_2 (0 : Int)) cs_2 (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Int) ((0 : Int)) (top) (ks_2)) u (Znth e ns (0 : Int)) c0 c1) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2))

noncomputable def solver_entail_wit_12_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH18 : ((0 : Int) <= top)) (PreH19 : (top <= n)) (PreH20 : ((0 : Int) <= c0)) (PreH21 : ((0 : Int) <= c1)) (PreH22 : ((c0 + c1) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH26 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH28 : (((@Zlength Int) (before)) = (n + 1))) (PreH29 : (((@Zlength Int) (ks)) = (n + 1))) (PreH30 : (ColourValues n before)) (PreH31 : (ParityRespected comments before)) (PreH32 : (ColouredClosed comments before)) (PreH33 : (MaxImpostersOn n comments before total)) (PreH34 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH35 : ((Znth s before (0 : Int)) = (-1))) (PreH36 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH38 : (ForwardStar n m m hs ns ts ws comments)) (PreH39 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentFrontierStrong n comments before_2 cs_2 finished_2 ((@sublist Int) ((0 : Int)) (top) (ks_2)) c0 c1) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH18 : ((0 : Int) <= top)) (PreH19 : (top <= n)) (PreH20 : ((0 : Int) <= c0)) (PreH21 : ((0 : Int) <= c1)) (PreH22 : ((c0 + c1) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH26 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH28 : (((@Zlength Int) (before)) = (n + 1))) (PreH29 : (((@Zlength Int) (ks)) = (n + 1))) (PreH30 : (ColourValues n before)) (PreH31 : (ParityRespected comments before)) (PreH32 : (ColouredClosed comments before)) (PreH33 : (MaxImpostersOn n comments before total)) (PreH34 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH35 : ((Znth s before (0 : Int)) = (-1))) (PreH36 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH38 : (ForwardStar n m m hs ns ts ws comments)) (PreH39 : (ForwardStarRanges n m hs ns ts ws)) ,
  TT && emp 
|--
  EX before_2 : (List Int), EX finished_2 : (List Int),
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ (ComponentFrontierStrong n comments before_2 cs finished_2 ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs (0 : Int)) = 1)) (PreH18 : ((0 : Int) <= top)) (PreH19 : (top <= n)) (PreH20 : ((0 : Int) <= c0)) (PreH21 : ((0 : Int) <= c1)) (PreH22 : ((c0 + c1) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH26 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH28 : (((@Zlength Int) (before)) = (n + 1))) (PreH29 : (((@Zlength Int) (ks)) = (n + 1))) (PreH30 : (ColourValues n before)) (PreH31 : (ParityRespected comments before)) (PreH32 : (ColouredClosed comments before)) (PreH33 : (MaxImpostersOn n comments before total)) (PreH34 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH35 : ((Znth s before (0 : Int)) = (-1))) (PreH36 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH38 : (ForwardStar n m m hs ns ts ws comments)) (PreH39 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX finished_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks_2 (0 : Int))) ∧ ((Znth j ks_2 (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentFrontierStrong n comments before_2 cs_2 finished_2 ((@sublist Int) ((0 : Int)) (top) (ks_2)) c0 c1) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs (0 : Int)) = 1)) (PreH18 : ((0 : Int) <= top)) (PreH19 : (top <= n)) (PreH20 : ((0 : Int) <= c0)) (PreH21 : ((0 : Int) <= c1)) (PreH22 : ((c0 + c1) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH26 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH28 : (((@Zlength Int) (before)) = (n + 1))) (PreH29 : (((@Zlength Int) (ks)) = (n + 1))) (PreH30 : (ColourValues n before)) (PreH31 : (ParityRespected comments before)) (PreH32 : (ColouredClosed comments before)) (PreH33 : (MaxImpostersOn n comments before total)) (PreH34 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH35 : ((Znth s before (0 : Int)) = (-1))) (PreH36 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH38 : (ForwardStar n m m hs ns ts ws comments)) (PreH39 : (ForwardStarRanges n m hs ns ts ws)) ,
  TT && emp 
|--
  EX before_2 : (List Int), EX finished_2 : (List Int),
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ (ComponentFrontierStrong n comments before_2 cs finished_2 ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1) ”
  &&  emp
)

noncomputable def solver_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (((@Zlength Int) (comment_sources)) = m)) (PreH7 : (((@Zlength Int) (comment_targets)) = m)) (PreH8 : (((@Zlength Int) (comment_kinds)) = m)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= n)) (PreH14 : ((0 : Int) <= top)) (PreH15 : (top <= n)) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH20 : (((@Zlength Int) (before)) = (n + 1))) (PreH21 : (((@Zlength Int) (ks)) = (n + 1))) (PreH22 : (ColourValues n before)) (PreH23 : (ParityRespected comments before)) (PreH24 : (ColouredClosed comments before)) (PreH25 : (MaxImpostersOn n comments before total)) (PreH26 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH27 : ((Znth s before (0 : Int)) = (-1))) (PreH28 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH29 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH30 : (ForwardStar n m m hs ns ts ws comments)) (PreH31 : (ForwardStarRanges n m hs ns ts ws)) (PreH32 : (top = (0 : Int))) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX before_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int), EX vertices : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (top = (0 : Int)) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs_2 (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentCompleteStrong n comments before_2 cs_2 vertices c0 c1) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (((@Zlength Int) (comment_sources)) = m)) (PreH7 : (((@Zlength Int) (comment_targets)) = m)) (PreH8 : (((@Zlength Int) (comment_kinds)) = m)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= n)) (PreH14 : ((0 : Int) <= top)) (PreH15 : (top <= n)) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH20 : (((@Zlength Int) (before)) = (n + 1))) (PreH21 : (((@Zlength Int) (ks)) = (n + 1))) (PreH22 : (ColourValues n before)) (PreH23 : (ParityRespected comments before)) (PreH24 : (ColouredClosed comments before)) (PreH25 : (MaxImpostersOn n comments before total)) (PreH26 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH27 : ((Znth s before (0 : Int)) = (-1))) (PreH28 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH29 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH30 : (ForwardStar n m m hs ns ts ws comments)) (PreH31 : (ForwardStarRanges n m hs ns ts ws)) (PreH32 : (top = (0 : Int))) ,
  TT && emp 
|--
  EX before_2 : (List Int), EX vertices : (List Int),
  “ (((@Zlength Int) (before_2)) = (n + 1)) ” &&
  “ (ColourValues n before_2) ” &&
  “ (ParityRespected comments before_2) ” &&
  “ (ColouredClosed comments before_2) ” &&
  “ (MaxImpostersOn n comments before_2 total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before_2 (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before_2 (0 : Int)) = (-1)) ” &&
  “ (ComponentCompleteStrong n comments before_2 cs vertices c0 c1) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= (s + 1)) ” &&
  “ ((s + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (total + c0)) ” &&
  “ ((total + c0) <= n) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ” &&
  “ (ColourValues n cs_2) ” &&
  “ (ParityRespected comments cs_2) ” &&
  “ (ColouredClosed comments cs_2) ” &&
  “ (MaxImpostersOn n comments cs_2 (total + c0)) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < (s + 1))) -> ((Znth v cs_2 (0 : Int)) ≠ (-1))) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  TT && emp 
|--
  “ forall (v : Int), (((1 <= v) ∧ (v < (s + 1))) -> ((Znth v cs (0 : Int)) ≠ (-1))) ” &&
  “ (MaxImpostersOn n comments cs (total + c0)) ” &&
  “ (ColouredClosed comments cs) ” &&
  “ (ParityRespected comments cs) ” &&
  “ (ColourValues n cs) ” &&
  “ ((total + c0) <= n) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  forall (v : Int), (((1 <= v) ∧ (v < (s + 1))) -> ((Znth v cs (0 : Int)) ≠ (-1)))

noncomputable def solver_entail_wit_14_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  (MaxImpostersOn n comments cs (total + c0))

noncomputable def solver_entail_wit_14_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  (ColouredClosed comments cs)

noncomputable def solver_entail_wit_14_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  (ParityRespected comments cs)

noncomputable def solver_entail_wit_14_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  (ColourValues n cs)

noncomputable def solver_entail_wit_14_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((total + c0) <= n)

noncomputable def solver_entail_wit_14_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= (s + 1)) ” &&
  “ ((s + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (total + c1)) ” &&
  “ ((total + c1) <= n) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ” &&
  “ (ColourValues n cs_2) ” &&
  “ (ParityRespected comments cs_2) ” &&
  “ (ColouredClosed comments cs_2) ” &&
  “ (MaxImpostersOn n comments cs_2 (total + c1)) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < (s + 1))) -> ((Znth v cs_2 (0 : Int)) ≠ (-1))) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  TT && emp 
|--
  “ forall (v : Int), (((1 <= v) ∧ (v < (s + 1))) -> ((Znth v cs (0 : Int)) ≠ (-1))) ” &&
  “ (MaxImpostersOn n comments cs (total + c1)) ” &&
  “ (ColouredClosed comments cs) ” &&
  “ (ParityRespected comments cs) ” &&
  “ (ColourValues n cs) ” &&
  “ ((total + c1) <= n) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  forall (v : Int), (((1 <= v) ∧ (v < (s + 1))) -> ((Znth v cs (0 : Int)) ≠ (-1)))

noncomputable def solver_entail_wit_14_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  (MaxImpostersOn n comments cs (total + c1))

noncomputable def solver_entail_wit_14_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  (ColouredClosed comments cs)

noncomputable def solver_entail_wit_14_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  (ParityRespected comments cs)

noncomputable def solver_entail_wit_14_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  (ColourValues n cs)

noncomputable def solver_entail_wit_14_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (vertices : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (top = (0 : Int))) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : (((@Zlength Int) (before)) = (n + 1))) (PreH20 : (((@Zlength Int) (ks)) = (n + 1))) (PreH21 : (ColourValues n before)) (PreH22 : (ParityRespected comments before)) (PreH23 : (ColouredClosed comments before)) (PreH24 : (MaxImpostersOn n comments before total)) (PreH25 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH26 : ((Znth s before (0 : Int)) = (-1))) (PreH27 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1)) (PreH29 : (ForwardStar n m m hs ns ts ws comments)) (PreH30 : (ForwardStarRanges n m hs ns ts ws)) ,
  ((total + c1) <= n)

noncomputable def solver_entail_wit_14_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth s cs (0 : Int)) >= (0 : Int))) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1))) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments)) (PreH17 : (ForwardStarRanges n m hs ns ts ws)) (PreH18 : (ColourValues n cs)) (PreH19 : (ParityRespected comments cs)) (PreH20 : (ColouredClosed comments cs)) (PreH21 : (MaxImpostersOn n comments cs total)) (PreH22 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH23 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= (s + 1)) ” &&
  “ ((s + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments) ” &&
  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2) ” &&
  “ (ColourValues n cs_2) ” &&
  “ (ParityRespected comments cs_2) ” &&
  “ (ColouredClosed comments cs_2) ” &&
  “ (MaxImpostersOn n comments cs_2 total) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < (s + 1))) -> ((Znth v cs_2 (0 : Int)) ≠ (-1))) ” &&
  “ (((@Zlength Int) (ks_2)) = (n + 1)) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)

noncomputable def solver_entail_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (s > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= (n + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (ForwardStar n m m hs ns ts ws comments)) (PreH16 : (ForwardStarRanges n m hs ns ts ws)) (PreH17 : (ColourValues n cs)) (PreH18 : (ParityRespected comments cs)) (PreH19 : (ColouredClosed comments cs)) (PreH20 : (MaxImpostersOn n comments cs total)) (PreH21 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH22 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  EX hs_2 : (List Int), EX ns_2 : (List Int), EX ts_2 : (List Int), EX ws_2 : (List Int), EX cs_2 : (List Int), EX ks_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (Spec n comments total) ”
  &&  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs_2)
  ** (intArray.full nxt (2 * m) ns_2)
  ** (intArray.full «to» (2 * m) ts_2)
  ** (intArray.full wt (2 * m) ws_2)
  ** (intArray.full color (n + 1) cs_2)
  ** (intArray.full stack_ (n + 1) ks_2)
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (s > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= (n + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (ForwardStar n m m hs ns ts ws comments)) (PreH16 : (ForwardStarRanges n m hs ns ts ws)) (PreH17 : (ColourValues n cs)) (PreH18 : (ParityRespected comments cs)) (PreH19 : (ColouredClosed comments cs)) (PreH20 : (MaxImpostersOn n comments cs total)) (PreH21 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH22 : (((@Zlength Int) (ks)) = (n + 1))) ,
  TT && emp 
|--
  “ (Spec n comments total) ”
  &&  emp
)

noncomputable def solver_entail_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (s > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= (n + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (ForwardStar n m m hs ns ts ws comments)) (PreH16 : (ForwardStarRanges n m hs ns ts ws)) (PreH17 : (ColourValues n cs)) (PreH18 : (ParityRespected comments cs)) (PreH19 : (ColouredClosed comments cs)) (PreH20 : (MaxImpostersOn n comments cs total)) (PreH21 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH22 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (Spec n comments total)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (total : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= n)) (PreH8 : (Spec n comments total)) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (Spec n comments total) ”
  &&  (intArray.full_shape comment_u m)
  ** (intArray.full_shape comment_v m)
  ** (intArray.full_shape comment_diff m)
  ** (intArray.full_shape head (n + 1))
  ** (intArray.full_shape nxt (2 * m))
  ** (intArray.full_shape «to» (2 * m))
  ** (intArray.full_shape wt (2 * m))
  ** (intArray.full_shape color (n + 1))
  ** (intArray.full_shape stack_ (n + 1))
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (total : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= n)) (PreH8 : (Spec n comments total)) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  (intArray.full_shape comment_u m)
  ** (intArray.full_shape comment_v m)
  ** (intArray.full_shape comment_diff m)
  ** (intArray.full_shape head (n + 1))
  ** (intArray.full_shape nxt (2 * m))
  ** (intArray.full_shape «to» (2 * m))
  ** (intArray.full_shape wt (2 * m))
  ** (intArray.full_shape color (n + 1))
  ** (intArray.full_shape stack_ (n + 1))
)

noncomputable def solver_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (total : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= n)) (PreH8 : (Spec n comments total)) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  (intArray.full_shape comment_u m)
  ** (intArray.full_shape comment_v m)
  ** (intArray.full_shape comment_diff m)
  ** (intArray.full_shape head (n + 1))
  ** (intArray.full_shape nxt (2 * m))
  ** (intArray.full_shape «to» (2 * m))
  ** (intArray.full_shape wt (2 * m))
  ** (intArray.full_shape color (n + 1))
  ** (intArray.full_shape stack_ (n + 1))

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) (u : Int) (v : Int) (want : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (1 <= s)) (PreH7 : (s <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= n)) (PreH12 : ((0 : Int) <= c0)) (PreH13 : ((0 : Int) <= c1)) (PreH14 : ((c0 + c1) <= n)) (PreH15 : ((0 : Int) <= e)) (PreH16 : (e < (2 * m))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : ((0 : Int) <= want)) (PreH22 : (want <= 1)) (PreH23 : (Spec n comments (-1))) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (Spec n comments (-1)) ”
  &&  (intArray.full_shape comment_u m)
  ** (intArray.full_shape comment_v m)
  ** (intArray.full_shape comment_diff m)
  ** (intArray.full_shape head (n + 1))
  ** (intArray.full_shape nxt (2 * m))
  ** (intArray.full_shape «to» (2 * m))
  ** (intArray.full_shape wt (2 * m))
  ** (intArray.full_shape color (n + 1))
  ** (intArray.full_shape stack_ (n + 1))
) ∨
(
forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) (u : Int) (v : Int) (want : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (1 <= s)) (PreH7 : (s <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= n)) (PreH12 : ((0 : Int) <= c0)) (PreH13 : ((0 : Int) <= c1)) (PreH14 : ((c0 + c1) <= n)) (PreH15 : ((0 : Int) <= e)) (PreH16 : (e < (2 * m))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : ((0 : Int) <= want)) (PreH22 : (want <= 1)) (PreH23 : (Spec n comments (-1))) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  (intArray.full_shape comment_u m)
  ** (intArray.full_shape comment_v m)
  ** (intArray.full_shape comment_diff m)
  ** (intArray.full_shape head (n + 1))
  ** (intArray.full_shape nxt (2 * m))
  ** (intArray.full_shape «to» (2 * m))
  ** (intArray.full_shape wt (2 * m))
  ** (intArray.full_shape color (n + 1))
  ** (intArray.full_shape stack_ (n + 1))
)

noncomputable def solver_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) (u : Int) (v : Int) (want : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (1 <= s)) (PreH7 : (s <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= n)) (PreH10 : ((0 : Int) <= top)) (PreH11 : (top <= n)) (PreH12 : ((0 : Int) <= c0)) (PreH13 : ((0 : Int) <= c1)) (PreH14 : ((c0 + c1) <= n)) (PreH15 : ((0 : Int) <= e)) (PreH16 : (e < (2 * m))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : ((0 : Int) <= want)) (PreH22 : (want <= 1)) (PreH23 : (Spec n comments (-1))) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  (intArray.full_shape comment_u m)
  ** (intArray.full_shape comment_v m)
  ** (intArray.full_shape comment_diff m)
  ** (intArray.full_shape head (n + 1))
  ** (intArray.full_shape nxt (2 * m))
  ** (intArray.full_shape «to» (2 * m))
  ** (intArray.full_shape wt (2 * m))
  ** (intArray.full_shape color (n + 1))
  ** (intArray.full_shape stack_ (n + 1))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (((@Zlength Int) (hs)) = (n + 1))) (PreH14 : (((@Zlength Int) (ns)) = (2 * m))) (PreH15 : (((@Zlength Int) (ts)) = (2 * m))) (PreH16 : (((@Zlength Int) (ws)) = (2 * m))) (PreH17 : (((@Zlength Int) (cs)) = (n + 1))) (PreH18 : (((@Zlength Int) (ks)) = (n + 1))) (PreH19 : (HeadsInitialised hs v)) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (v <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) <= n)) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))) ≠ ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = (0 : Int)) ∨ (((@Prod.snd (Int × Int) Int) ((Znth i comments __default))) = 1))) ∧ ((Znth i comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i comments __default))))))) ∧ ((Znth i comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i comments __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= (n + 1)) ” &&
  “ (((@Zlength Int) (hs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ns)) = (2 * m)) ” &&
  “ (((@Zlength Int) (ts)) = (2 * m)) ” &&
  “ (((@Zlength Int) (ws)) = (2 * m)) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (HeadsInitialised hs v) ”
  &&  (((head + (v * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i head v (0 : Int) (n + 1) hs)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (i < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m i hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n i hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((comment_v + (i * sizeof(INT)))) # Int |-> ((Znth i comment_targets (0 : Int))))
  ** (intArray.missing_i comment_v i (0 : Int) m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (i < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m i hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n i hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((comment_u + (i * sizeof(INT)))) # Int |-> ((Znth i comment_sources (0 : Int))))
  ** (intArray.missing_i comment_u i (0 : Int) m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (i < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m i hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n i hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((«to» + ((2 * i) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i «to» (2 * i) (0 : Int) (2 * m) ts)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full «to» (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (i < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m i hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n i hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((comment_diff + (i * sizeof(INT)))) # Int |-> ((Znth i comment_kinds (0 : Int))))
  ** (intArray.missing_i comment_diff i (0 : Int) m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (i < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m i hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n i hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((wt + ((2 * i) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i wt (2 * i) (0 : Int) (2 * m) ws)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (i < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m i hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n i hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((head + ((Znth i comment_sources (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))))
  ** (intArray.missing_i head (Znth i comment_sources (0 : Int)) (0 : Int) (n + 1) hs)
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full head (n + 1) hs)
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (i < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m i hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n i hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((nxt + ((2 * i) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i nxt (2 * i) (0 : Int) (2 * m) ns)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (i < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m i hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n i hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((head + ((Znth i comment_sources (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i head (Znth i comment_sources (0 : Int)) (0 : Int) (n + 1) hs)
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (i < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m i hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n i hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((«to» + (((2 * i) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i «to» ((2 * i) + 1) (0 : Int) (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))
  ** (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (i < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m i hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n i hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((comment_diff + (i * sizeof(INT)))) # Int |-> ((Znth i comment_kinds (0 : Int))))
  ** (intArray.missing_i comment_diff i (0 : Int) m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (i < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m i hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n i hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((wt + (((2 * i) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i wt ((2 * i) + 1) (0 : Int) (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full wt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (i < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m i hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n i hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((head + ((Znth i comment_targets (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i comment_targets (0 : Int)) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)) (0 : Int))))
  ** (intArray.missing_i head (Znth i comment_targets (0 : Int)) (0 : Int) (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (i < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m i hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n i hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((nxt + (((2 * i) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i nxt ((2 * i) + 1) (0 : Int) (2 * m) ((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))
  ** (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments)) (PreH15 : (ForwardStarRanges n i hs ns ts ws)) (PreH16 : (((@Zlength Int) (cs)) = (n + 1))) (PreH17 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full nxt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth (Znth i comment_targets (0 : Int)) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))))
  ** (intArray.full head (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (i < m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> (((((1 <= (Znth i comment_sources (0 : Int))) ∧ ((Znth i comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth i comment_targets (0 : Int)))) ∧ ((Znth i comment_targets (0 : Int)) <= n)) ∧ (((Znth i comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth i comment_kinds (0 : Int)) = 1)))) ” &&
  “ (ForwardStar n m i hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n i hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((head + ((Znth i comment_targets (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i head (Znth i comment_targets (0 : Int)) (0 : Int) (n + 1) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)))
  ** (intArray.full nxt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth (Znth i comment_targets (0 : Int)) ((@replace_Znth Int) ((Znth i comment_sources (0 : Int))) ((2 * i)) (hs)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (Znth i comment_sources (0 : Int)) hs (0 : Int))) (ns)))))
  ** (intArray.full wt (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_kinds (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_kinds (0 : Int))) (ws)))))
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full «to» (2 * m) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth i comment_sources (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth i comment_targets (0 : Int))) (ts)))))
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (v : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1))) (PreH13 : (ForwardStar n m m hs ns ts ws comments)) (PreH14 : (ForwardStarRanges n m hs ns ts ws)) (PreH15 : (((@Zlength Int) (cs)) = (n + 1))) (PreH16 : (((@Zlength Int) (ks)) = (n + 1))) (PreH17 : (ColoursInitialised cs v)) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (v <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= (n + 1)) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ” &&
  “ (((@Zlength Int) (cs)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColoursInitialised cs v) ”
  &&  (((color + (v * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i color v (0 : Int) (n + 1) cs)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (s <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= (n + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (ForwardStar n m m hs ns ts ws comments)) (PreH16 : (ForwardStarRanges n m hs ns ts ws)) (PreH17 : (ColourValues n cs)) (PreH18 : (ParityRespected comments cs)) (PreH19 : (ColouredClosed comments cs)) (PreH20 : (MaxImpostersOn n comments cs total)) (PreH21 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH22 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (s <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= (n + 1)) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ” &&
  “ (ColourValues n cs) ” &&
  “ (ParityRespected comments cs) ” &&
  “ (ColouredClosed comments cs) ” &&
  “ (MaxImpostersOn n comments cs total) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1))) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((color + (s * sizeof(INT)))) # Int |-> ((Znth s cs (0 : Int))))
  ** (intArray.missing_i color s (0 : Int) (n + 1) cs)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth s cs (0 : Int)) < (0 : Int))) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1))) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments)) (PreH17 : (ForwardStarRanges n m hs ns ts ws)) (PreH18 : (ColourValues n cs)) (PreH19 : (ParityRespected comments cs)) (PreH20 : (ColouredClosed comments cs)) (PreH21 : (MaxImpostersOn n comments cs total)) (PreH22 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH23 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((Znth s cs (0 : Int)) < (0 : Int)) ” &&
  “ (s <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= (n + 1)) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ” &&
  “ (ColourValues n cs) ” &&
  “ (ParityRespected comments cs) ” &&
  “ (ColouredClosed comments cs) ” &&
  “ (MaxImpostersOn n comments cs total) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1))) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((color + (s * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i color s (0 : Int) (n + 1) cs)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (cs : (List Int)) (ks : (List Int)) (s : Int) (total : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth s cs (0 : Int)) < (0 : Int))) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1))) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments)) (PreH17 : (ForwardStarRanges n m hs ns ts ws)) (PreH18 : (ColourValues n cs)) (PreH19 : (ParityRespected comments cs)) (PreH20 : (ColouredClosed comments cs)) (PreH21 : (MaxImpostersOn n comments cs total)) (PreH22 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1)))) (PreH23 : (((@Zlength Int) (ks)) = (n + 1))) ,
  (intArray.full color (n + 1) ((@replace_Znth Int) (s) ((0 : Int)) (cs)))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((Znth s cs (0 : Int)) < (0 : Int)) ” &&
  “ (s <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= (n + 1)) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ” &&
  “ (ColourValues n cs) ” &&
  “ (ParityRespected comments cs) ” &&
  “ (ColouredClosed comments cs) ” &&
  “ (MaxImpostersOn n comments cs total) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v cs (0 : Int)) ≠ (-1))) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ”
  &&  (((stack_ + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i stack_ (0 : Int) (0 : Int) (n + 1) ks)
  ** (intArray.full color (n + 1) ((@replace_Znth Int) (s) ((0 : Int)) (cs)))
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (((@Zlength Int) (comment_sources)) = m)) (PreH7 : (((@Zlength Int) (comment_targets)) = m)) (PreH8 : (((@Zlength Int) (comment_kinds)) = m)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= n)) (PreH14 : ((0 : Int) <= top)) (PreH15 : (top <= n)) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH20 : (((@Zlength Int) (before)) = (n + 1))) (PreH21 : (((@Zlength Int) (ks)) = (n + 1))) (PreH22 : (ColourValues n before)) (PreH23 : (ParityRespected comments before)) (PreH24 : (ColouredClosed comments before)) (PreH25 : (MaxImpostersOn n comments before total)) (PreH26 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH27 : ((Znth s before (0 : Int)) = (-1))) (PreH28 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH29 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH30 : (ForwardStar n m m hs ns ts ws comments)) (PreH31 : (ForwardStarRanges n m hs ns ts ws)) (PreH32 : (top ≠ (0 : Int))) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ” &&
  “ (top ≠ (0 : Int)) ”
  &&  (((stack_ + ((top - 1) * sizeof(INT)))) # Int |-> ((Znth (top - 1) ks (0 : Int))))
  ** (intArray.missing_i stack_ (top - 1) (0 : Int) (n + 1) ks)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH6 : (((@Zlength Int) (comment_sources)) = m)) (PreH7 : (((@Zlength Int) (comment_targets)) = m)) (PreH8 : (((@Zlength Int) (comment_kinds)) = m)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= n)) (PreH14 : ((0 : Int) <= top)) (PreH15 : (top <= n)) (PreH16 : ((0 : Int) <= c0)) (PreH17 : ((0 : Int) <= c1)) (PreH18 : ((c0 + c1) <= n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH20 : (((@Zlength Int) (before)) = (n + 1))) (PreH21 : (((@Zlength Int) (ks)) = (n + 1))) (PreH22 : (ColourValues n before)) (PreH23 : (ParityRespected comments before)) (PreH24 : (ColouredClosed comments before)) (PreH25 : (MaxImpostersOn n comments before total)) (PreH26 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH27 : ((Znth s before (0 : Int)) = (-1))) (PreH28 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH29 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH30 : (ForwardStar n m m hs ns ts ws comments)) (PreH31 : (ForwardStarRanges n m hs ns ts ws)) (PreH32 : (top ≠ (0 : Int))) ,
  (intArray.full stack_ (n + 1) ks)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ” &&
  “ (top ≠ (0 : Int)) ”
  &&  (((color + ((Znth (top - 1) ks (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth (top - 1) ks (0 : Int)) cs (0 : Int))))
  ** (intArray.missing_i color (Znth (top - 1) ks (0 : Int)) (0 : Int) (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth (top - 1) ks (0 : Int)) cs (0 : Int)) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : ((0 : Int) <= top)) (PreH16 : (top <= n)) (PreH17 : ((0 : Int) <= c0)) (PreH18 : ((0 : Int) <= c1)) (PreH19 : ((c0 + c1) <= n)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (before)) = (n + 1))) (PreH22 : (((@Zlength Int) (ks)) = (n + 1))) (PreH23 : (ColourValues n before)) (PreH24 : (ParityRespected comments before)) (PreH25 : (ColouredClosed comments before)) (PreH26 : (MaxImpostersOn n comments before total)) (PreH27 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH28 : ((Znth s before (0 : Int)) = (-1))) (PreH29 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH31 : (ForwardStar n m m hs ns ts ws comments)) (PreH32 : (ForwardStarRanges n m hs ns ts ws)) (PreH33 : (top ≠ (0 : Int))) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
|--
  “ ((Znth (Znth (top - 1) ks (0 : Int)) cs (0 : Int)) = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ” &&
  “ (top ≠ (0 : Int)) ”
  &&  (((head + ((Znth (top - 1) ks (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int))))
  ** (intArray.missing_i head (Znth (top - 1) ks (0 : Int)) (0 : Int) (n + 1) hs)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (top : Int) (c0 : Int) (c1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth (top - 1) ks (0 : Int)) cs (0 : Int)) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : ((0 : Int) <= top)) (PreH16 : (top <= n)) (PreH17 : ((0 : Int) <= c0)) (PreH18 : ((0 : Int) <= c1)) (PreH19 : ((c0 + c1) <= n)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (before)) = (n + 1))) (PreH22 : (((@Zlength Int) (ks)) = (n + 1))) (PreH23 : (ColourValues n before)) (PreH24 : (ParityRespected comments before)) (PreH25 : (ColouredClosed comments before)) (PreH26 : (MaxImpostersOn n comments before total)) (PreH27 : forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1)))) (PreH28 : ((Znth s before (0 : Int)) = (-1))) (PreH29 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1)) (PreH31 : (ForwardStar n m m hs ns ts ws comments)) (PreH32 : (ForwardStarRanges n m hs ns ts ws)) (PreH33 : (top ≠ (0 : Int))) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
|--
  “ ((Znth (Znth (top - 1) ks (0 : Int)) cs (0 : Int)) ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < s)) -> ((Znth v before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentFrontierStrong n comments before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ” &&
  “ (top ≠ (0 : Int)) ”
  &&  (((head + ((Znth (top - 1) ks (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth (top - 1) ks (0 : Int)) hs (0 : Int))))
  ** (intArray.missing_i head (Znth (top - 1) ks (0 : Int)) (0 : Int) (n + 1) hs)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH18 : ((0 : Int) <= top)) (PreH19 : (top <= n)) (PreH20 : ((0 : Int) <= c0)) (PreH21 : ((0 : Int) <= c1)) (PreH22 : ((c0 + c1) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH26 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH28 : (((@Zlength Int) (before)) = (n + 1))) (PreH29 : (((@Zlength Int) (ks)) = (n + 1))) (PreH30 : (ColourValues n before)) (PreH31 : (ParityRespected comments before)) (PreH32 : (ColouredClosed comments before)) (PreH33 : (MaxImpostersOn n comments before total)) (PreH34 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH35 : ((Znth s before (0 : Int)) = (-1))) (PreH36 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH38 : (ForwardStar n m m hs ns ts ws comments)) (PreH39 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((color + (u * sizeof(INT)))) # Int |-> ((Znth u cs (0 : Int))))
  ** (intArray.missing_i color u (0 : Int) (n + 1) cs)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH18 : ((0 : Int) <= top)) (PreH19 : (top <= n)) (PreH20 : ((0 : Int) <= c0)) (PreH21 : ((0 : Int) <= c1)) (PreH22 : ((c0 + c1) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH26 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH28 : (((@Zlength Int) (before)) = (n + 1))) (PreH29 : (((@Zlength Int) (ks)) = (n + 1))) (PreH30 : (ColourValues n before)) (PreH31 : (ParityRespected comments before)) (PreH32 : (ColouredClosed comments before)) (PreH33 : (MaxImpostersOn n comments before total)) (PreH34 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH35 : ((Znth s before (0 : Int)) = (-1))) (PreH36 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH38 : (ForwardStar n m m hs ns ts ws comments)) (PreH39 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((wt + (e * sizeof(INT)))) # Int |-> ((Znth e ws (0 : Int))))
  ** (intArray.missing_i wt e (0 : Int) (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs (0 : Int)) = 1)) (PreH18 : ((0 : Int) <= top)) (PreH19 : (top <= n)) (PreH20 : ((0 : Int) <= c0)) (PreH21 : ((0 : Int) <= c1)) (PreH22 : ((c0 + c1) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH26 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH28 : (((@Zlength Int) (before)) = (n + 1))) (PreH29 : (((@Zlength Int) (ks)) = (n + 1))) (PreH30 : (ColourValues n before)) (PreH31 : (ParityRespected comments before)) (PreH32 : (ColouredClosed comments before)) (PreH33 : (MaxImpostersOn n comments before total)) (PreH34 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH35 : ((Znth s before (0 : Int)) = (-1))) (PreH36 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH38 : (ForwardStar n m m hs ns ts ws comments)) (PreH39 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((color + (u * sizeof(INT)))) # Int |-> ((Znth u cs (0 : Int))))
  ** (intArray.missing_i color u (0 : Int) (n + 1) cs)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs (0 : Int)) = 1)) (PreH18 : ((0 : Int) <= top)) (PreH19 : (top <= n)) (PreH20 : ((0 : Int) <= c0)) (PreH21 : ((0 : Int) <= c1)) (PreH22 : ((c0 + c1) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH26 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH28 : (((@Zlength Int) (before)) = (n + 1))) (PreH29 : (((@Zlength Int) (ks)) = (n + 1))) (PreH30 : (ColourValues n before)) (PreH31 : (ParityRespected comments before)) (PreH32 : (ColouredClosed comments before)) (PreH33 : (MaxImpostersOn n comments before total)) (PreH34 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH35 : ((Znth s before (0 : Int)) = (-1))) (PreH36 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH38 : (ForwardStar n m m hs ns ts ws comments)) (PreH39 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((wt + (e * sizeof(INT)))) # Int |-> ((Znth e ws (0 : Int))))
  ** (intArray.missing_i wt e (0 : Int) (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH18 : ((0 : Int) <= top)) (PreH19 : (top <= n)) (PreH20 : ((0 : Int) <= c0)) (PreH21 : ((0 : Int) <= c1)) (PreH22 : ((c0 + c1) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH26 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH28 : (((@Zlength Int) (before)) = (n + 1))) (PreH29 : (((@Zlength Int) (ks)) = (n + 1))) (PreH30 : (ColourValues n before)) (PreH31 : (ParityRespected comments before)) (PreH32 : (ColouredClosed comments before)) (PreH33 : (MaxImpostersOn n comments before total)) (PreH34 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH35 : ((Znth s before (0 : Int)) = (-1))) (PreH36 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH38 : (ForwardStar n m m hs ns ts ws comments)) (PreH39 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((«to» + (e * sizeof(INT)))) # Int |-> ((Znth e ts (0 : Int))))
  ** (intArray.missing_i «to» e (0 : Int) (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs (0 : Int)) = 1)) (PreH18 : ((0 : Int) <= top)) (PreH19 : (top <= n)) (PreH20 : ((0 : Int) <= c0)) (PreH21 : ((0 : Int) <= c1)) (PreH22 : ((c0 + c1) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH26 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH28 : (((@Zlength Int) (before)) = (n + 1))) (PreH29 : (((@Zlength Int) (ks)) = (n + 1))) (PreH30 : (ColourValues n before)) (PreH31 : (ParityRespected comments before)) (PreH32 : (ColouredClosed comments before)) (PreH33 : (MaxImpostersOn n comments before total)) (PreH34 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH35 : ((Znth s before (0 : Int)) = (-1))) (PreH36 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH38 : (ForwardStar n m m hs ns ts ws comments)) (PreH39 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((«to» + (e * sizeof(INT)))) # Int |-> ((Znth e ts (0 : Int))))
  ** (intArray.missing_i «to» e (0 : Int) (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH18 : ((0 : Int) <= top)) (PreH19 : (top <= n)) (PreH20 : ((0 : Int) <= c0)) (PreH21 : ((0 : Int) <= c1)) (PreH22 : ((c0 + c1) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH26 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH28 : (((@Zlength Int) (before)) = (n + 1))) (PreH29 : (((@Zlength Int) (ks)) = (n + 1))) (PreH30 : (ColourValues n before)) (PreH31 : (ParityRespected comments before)) (PreH32 : (ColouredClosed comments before)) (PreH33 : (MaxImpostersOn n comments before total)) (PreH34 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH35 : ((Znth s before (0 : Int)) = (-1))) (PreH36 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH38 : (ForwardStar n m m hs ns ts ws comments)) (PreH39 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((color + ((Znth e ts (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth e ts (0 : Int)) cs (0 : Int))))
  ** (intArray.missing_i color (Znth e ts (0 : Int)) (0 : Int) (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH7 : (((@Zlength Int) (comment_sources)) = m)) (PreH8 : (((@Zlength Int) (comment_targets)) = m)) (PreH9 : (((@Zlength Int) (comment_kinds)) = m)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs (0 : Int)) = 1)) (PreH18 : ((0 : Int) <= top)) (PreH19 : (top <= n)) (PreH20 : ((0 : Int) <= c0)) (PreH21 : ((0 : Int) <= c1)) (PreH22 : ((c0 + c1) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH26 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH28 : (((@Zlength Int) (before)) = (n + 1))) (PreH29 : (((@Zlength Int) (ks)) = (n + 1))) (PreH30 : (ColourValues n before)) (PreH31 : (ParityRespected comments before)) (PreH32 : (ColouredClosed comments before)) (PreH33 : (MaxImpostersOn n comments before total)) (PreH34 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH35 : ((Znth s before (0 : Int)) = (-1))) (PreH36 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH38 : (ForwardStar n m m hs ns ts ws comments)) (PreH39 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full wt (2 * m) ws)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((color + ((Znth e ts (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth e ts (0 : Int)) cs (0 : Int))))
  ** (intArray.missing_i color (Znth e ts (0 : Int)) (0 : Int) (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH19 : ((0 : Int) <= top)) (PreH20 : (top <= n)) (PreH21 : ((0 : Int) <= c0)) (PreH22 : ((0 : Int) <= c1)) (PreH23 : ((c0 + c1) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m))) (PreH26 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH27 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH29 : (((@Zlength Int) (before)) = (n + 1))) (PreH30 : (((@Zlength Int) (ks)) = (n + 1))) (PreH31 : (ColourValues n before)) (PreH32 : (ParityRespected comments before)) (PreH33 : (ColouredClosed comments before)) (PreH34 : (MaxImpostersOn n comments before total)) (PreH35 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH36 : ((Znth s before (0 : Int)) = (-1))) (PreH37 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH39 : (ForwardStar n m m hs ns ts ws comments)) (PreH40 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((color + ((Znth e ts (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i color (Znth e ts (0 : Int)) (0 : Int) (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs (0 : Int)) = 1)) (PreH19 : ((0 : Int) <= top)) (PreH20 : (top <= n)) (PreH21 : ((0 : Int) <= c0)) (PreH22 : ((0 : Int) <= c1)) (PreH23 : ((c0 + c1) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m))) (PreH26 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH27 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH29 : (((@Zlength Int) (before)) = (n + 1))) (PreH30 : (((@Zlength Int) (ks)) = (n + 1))) (PreH31 : (ColourValues n before)) (PreH32 : (ParityRespected comments before)) (PreH33 : (ColouredClosed comments before)) (PreH34 : (MaxImpostersOn n comments before total)) (PreH35 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH36 : ((Znth s before (0 : Int)) = (-1))) (PreH37 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH39 : (ForwardStar n m m hs ns ts ws comments)) (PreH40 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((color + ((Znth e ts (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i color (Znth e ts (0 : Int)) (0 : Int) (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH19 : ((0 : Int) <= top)) (PreH20 : (top <= n)) (PreH21 : ((0 : Int) <= c0)) (PreH22 : ((0 : Int) <= c1)) (PreH23 : ((c0 + c1) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m))) (PreH26 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH27 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH29 : (((@Zlength Int) (before)) = (n + 1))) (PreH30 : (((@Zlength Int) (ks)) = (n + 1))) (PreH31 : (ColourValues n before)) (PreH32 : (ParityRespected comments before)) (PreH33 : (ColouredClosed comments before)) (PreH34 : (MaxImpostersOn n comments before total)) (PreH35 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH36 : ((Znth s before (0 : Int)) = (-1))) (PreH37 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH39 : (ForwardStar n m m hs ns ts ws comments)) (PreH40 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full color (n + 1) ((@replace_Znth Int) ((Znth e ts (0 : Int))) ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) (cs)))
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((stack_ + (top * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i stack_ top (0 : Int) (n + 1) ks)
  ** (intArray.full color (n + 1) ((@replace_Znth Int) ((Znth e ts (0 : Int))) ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) (cs)))
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)

noncomputable def solver_partial_solve_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs (0 : Int)) = 1)) (PreH19 : ((0 : Int) <= top)) (PreH20 : (top <= n)) (PreH21 : ((0 : Int) <= c0)) (PreH22 : ((0 : Int) <= c1)) (PreH23 : ((c0 + c1) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m))) (PreH26 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH27 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH29 : (((@Zlength Int) (before)) = (n + 1))) (PreH30 : (((@Zlength Int) (ks)) = (n + 1))) (PreH31 : (ColourValues n before)) (PreH32 : (ParityRespected comments before)) (PreH33 : (ColouredClosed comments before)) (PreH34 : (MaxImpostersOn n comments before total)) (PreH35 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH36 : ((Znth s before (0 : Int)) = (-1))) (PreH37 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH39 : (ForwardStar n m m hs ns ts ws comments)) (PreH40 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full color (n + 1) ((@replace_Znth Int) ((Znth e ts (0 : Int))) ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) (cs)))
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((stack_ + (top * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i stack_ top (0 : Int) (n + 1) ks)
  ** (intArray.full color (n + 1) ((@replace_Znth Int) ((Znth e ts (0 : Int))) ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) (cs)))
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)

noncomputable def solver_partial_solve_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH19 : ((0 : Int) <= top)) (PreH20 : (top <= n)) (PreH21 : ((0 : Int) <= c0)) (PreH22 : ((0 : Int) <= c1)) (PreH23 : ((c0 + c1) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m))) (PreH26 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH27 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH29 : (((@Zlength Int) (before)) = (n + 1))) (PreH30 : (((@Zlength Int) (ks)) = (n + 1))) (PreH31 : (ColourValues n before)) (PreH32 : (ParityRespected comments before)) (PreH33 : (ColouredClosed comments before)) (PreH34 : (MaxImpostersOn n comments before total)) (PreH35 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH36 : ((Znth s before (0 : Int)) = (-1))) (PreH37 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH39 : (ForwardStar n m m hs ns ts ws comments)) (PreH40 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((color + ((Znth e ts (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth e ts (0 : Int)) cs (0 : Int))))
  ** (intArray.missing_i color (Znth e ts (0 : Int)) (0 : Int) (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs (0 : Int)) = 1)) (PreH19 : ((0 : Int) <= top)) (PreH20 : (top <= n)) (PreH21 : ((0 : Int) <= c0)) (PreH22 : ((0 : Int) <= c1)) (PreH23 : ((c0 + c1) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m))) (PreH26 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH27 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH29 : (((@Zlength Int) (before)) = (n + 1))) (PreH30 : (((@Zlength Int) (ks)) = (n + 1))) (PreH31 : (ColourValues n before)) (PreH32 : (ParityRespected comments before)) (PreH33 : (ColouredClosed comments before)) (PreH34 : (MaxImpostersOn n comments before total)) (PreH35 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH36 : ((Znth s before (0 : Int)) = (-1))) (PreH37 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH39 : (ForwardStar n m m hs ns ts ws comments)) (PreH40 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((color + ((Znth e ts (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth e ts (0 : Int)) cs (0 : Int))))
  ** (intArray.missing_i color (Znth e ts (0 : Int)) (0 : Int) (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH19 : ((0 : Int) <= top)) (PreH20 : (top <= n)) (PreH21 : ((0 : Int) <= c0)) (PreH22 : ((0 : Int) <= c1)) (PreH23 : ((c0 + c1) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m))) (PreH26 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH27 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH29 : (((@Zlength Int) (before)) = (n + 1))) (PreH30 : (((@Zlength Int) (ks)) = (n + 1))) (PreH31 : (ColourValues n before)) (PreH32 : (ParityRespected comments before)) (PreH33 : (ColouredClosed comments before)) (PreH34 : (MaxImpostersOn n comments before total)) (PreH35 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH36 : ((Znth s before (0 : Int)) = (-1))) (PreH37 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH39 : (ForwardStar n m m hs ns ts ws comments)) (PreH40 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full stack_ (n + 1) ((@replace_Znth Int) (top) ((Znth e ts (0 : Int))) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) ((Znth e ts (0 : Int))) ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) (cs)))
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
|--
  “ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((nxt + (e * sizeof(INT)))) # Int |-> ((Znth e ns (0 : Int))))
  ** (intArray.missing_i nxt e (0 : Int) (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ((@replace_Znth Int) (top) ((Znth e ts (0 : Int))) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) ((Znth e ts (0 : Int))) ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) (cs)))
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)

noncomputable def solver_partial_solve_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH8 : (((@Zlength Int) (comment_sources)) = m)) (PreH9 : (((@Zlength Int) (comment_targets)) = m)) (PreH10 : (((@Zlength Int) (comment_kinds)) = m)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs (0 : Int)) = 1)) (PreH19 : ((0 : Int) <= top)) (PreH20 : (top <= n)) (PreH21 : ((0 : Int) <= c0)) (PreH22 : ((0 : Int) <= c1)) (PreH23 : ((c0 + c1) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m))) (PreH26 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH27 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH29 : (((@Zlength Int) (before)) = (n + 1))) (PreH30 : (((@Zlength Int) (ks)) = (n + 1))) (PreH31 : (ColourValues n before)) (PreH32 : (ParityRespected comments before)) (PreH33 : (ColouredClosed comments before)) (PreH34 : (MaxImpostersOn n comments before total)) (PreH35 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH36 : ((Znth s before (0 : Int)) = (-1))) (PreH37 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH39 : (ForwardStar n m m hs ns ts ws comments)) (PreH40 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full stack_ (n + 1) ((@replace_Znth Int) (top) ((Znth e ts (0 : Int))) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) ((Znth e ts (0 : Int))) ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) (cs)))
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
|--
  “ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((nxt + (e * sizeof(INT)))) # Int |-> ((Znth e ns (0 : Int))))
  ** (intArray.missing_i nxt e (0 : Int) (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ((@replace_Znth Int) (top) ((Znth e ts (0 : Int))) (ks)))
  ** (intArray.full color (n + 1) ((@replace_Znth Int) ((Znth e ts (0 : Int))) ((Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) (cs)))
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)

noncomputable def solver_partial_solve_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) = (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))))) (PreH2 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH3 : (e ≠ (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH9 : (((@Zlength Int) (comment_sources)) = m)) (PreH10 : (((@Zlength Int) (comment_targets)) = m)) (PreH11 : (((@Zlength Int) (comment_kinds)) = m)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs (0 : Int)) = (0 : Int))) (PreH20 : ((0 : Int) <= top)) (PreH21 : (top <= n)) (PreH22 : ((0 : Int) <= c0)) (PreH23 : ((0 : Int) <= c1)) (PreH24 : ((c0 + c1) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m))) (PreH27 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH28 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH30 : (((@Zlength Int) (before)) = (n + 1))) (PreH31 : (((@Zlength Int) (ks)) = (n + 1))) (PreH32 : (ColourValues n before)) (PreH33 : (ParityRespected comments before)) (PreH34 : (ColouredClosed comments before)) (PreH35 : (MaxImpostersOn n comments before total)) (PreH36 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH37 : ((Znth s before (0 : Int)) = (-1))) (PreH38 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH40 : (ForwardStar n m m hs ns ts ws comments)) (PreH41 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) = (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) ” &&
  “ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((nxt + (e * sizeof(INT)))) # Int |-> ((Znth e ns (0 : Int))))
  ** (intArray.missing_i nxt e (0 : Int) (2 * m) ns)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full stack_ (n + 1) ks)

noncomputable def solver_partial_solve_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (comments : (List ((Int × Int) × Int))) (comment_sources : (List Int)) (comment_targets : (List Int)) (comment_kinds : (List Int)) (n : Int) (m : Int) (comment_u : Int) (comment_v : Int) (comment_diff : Int) (head : Int) (nxt : Int) («to» : Int) (wt : Int) (color : Int) (stack_ : Int) (hs : (List Int)) (ns : (List Int)) (ts : (List Int)) (ws : (List Int)) (before : (List Int)) (cs : (List Int)) (ks : (List Int)) (finished : (List Int)) (s : Int) (total : Int) (u : Int) (top : Int) (c0 : Int) (c1 : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) = (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int))))) (PreH2 : ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int))) (PreH3 : (e ≠ (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (comments)))) (PreH9 : (((@Zlength Int) (comment_sources)) = m)) (PreH10 : (((@Zlength Int) (comment_targets)) = m)) (PreH11 : (((@Zlength Int) (comment_kinds)) = m)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs (0 : Int)) = 1)) (PreH20 : ((0 : Int) <= top)) (PreH21 : (top <= n)) (PreH22 : ((0 : Int) <= c0)) (PreH23 : ((0 : Int) <= c1)) (PreH24 : ((c0 + c1) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m))) (PreH27 : ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m))))) (PreH28 : (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n)))) (PreH30 : (((@Zlength Int) (before)) = (n + 1))) (PreH31 : (((@Zlength Int) (ks)) = (n + 1))) (PreH32 : (ColourValues n before)) (PreH33 : (ParityRespected comments before)) (PreH34 : (ColouredClosed comments before)) (PreH35 : (MaxImpostersOn n comments before total)) (PreH36 : forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1)))) (PreH37 : ((Znth s before (0 : Int)) = (-1))) (PreH38 : ((Znth s cs (0 : Int)) ≠ (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1)) (PreH40 : (ForwardStar n m m hs ns ts ws comments)) (PreH41 : (ForwardStarRanges n m hs ns ts ws)) ,
  (intArray.full color (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full nxt (2 * m) ns)
  ** (intArray.full stack_ (n + 1) ks)
|--
  “ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) = (Z.lxor (Znth u cs (0 : Int)) (Znth e ws (0 : Int)))) ” &&
  “ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) >= (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 500000) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (comments))) ” &&
  “ (((@Zlength Int) (comment_sources)) = m) ” &&
  “ (((@Zlength Int) (comment_targets)) = m) ” &&
  “ (((@Zlength Int) (comment_kinds)) = m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < m)) -> (((((((((1 <= (Znth q comment_sources (0 : Int))) ∧ ((Znth q comment_sources (0 : Int)) <= n)) ∧ (1 <= (Znth q comment_targets (0 : Int)))) ∧ ((Znth q comment_targets (0 : Int)) <= n)) ∧ ((Znth q comment_sources (0 : Int)) ≠ (Znth q comment_targets (0 : Int)))) ∧ (((Znth q comment_kinds (0 : Int)) = (0 : Int)) ∨ ((Znth q comment_kinds (0 : Int)) = 1))) ∧ ((Znth q comment_sources (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_targets (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth q comments __default))))))) ∧ ((Znth q comment_kinds (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth q comments __default)))))) ” &&
  “ (1 <= s) ” &&
  “ (s <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= n) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((Znth u cs (0 : Int)) = 1) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= n) ” &&
  “ ((0 : Int) <= c0) ” &&
  “ ((0 : Int) <= c1) ” &&
  “ ((c0 + c1) <= n) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ ((e ≠ (-1)) -> (((((1 <= (Znth e ts (0 : Int))) ∧ ((Znth e ts (0 : Int)) <= n)) ∧ (((Znth e ws (0 : Int)) = (0 : Int)) ∨ ((Znth e ws (0 : Int)) = 1))) ∧ ((-1) <= (Znth e ns (0 : Int)))) ∧ ((Znth e ns (0 : Int)) < (2 * m)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e ts (0 : Int)) cs (0 : Int)) < (0 : Int))) -> (top < n)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < top)) -> ((1 <= (Znth j ks (0 : Int))) ∧ ((Znth j ks (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (before)) = (n + 1)) ” &&
  “ (((@Zlength Int) (ks)) = (n + 1)) ” &&
  “ (ColourValues n before) ” &&
  “ (ParityRespected comments before) ” &&
  “ (ColouredClosed comments before) ” &&
  “ (MaxImpostersOn n comments before total) ” &&
  “ forall (v0 : Int), (((1 <= v0) ∧ (v0 < s)) -> ((Znth v0 before (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth s before (0 : Int)) = (-1)) ” &&
  “ ((Znth s cs (0 : Int)) ≠ (-1)) ” &&
  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Int) ((0 : Int)) (top) (ks)) u e c0 c1) ” &&
  “ (ForwardStar n m m hs ns ts ws comments) ” &&
  “ (ForwardStarRanges n m hs ns ts ws) ”
  &&  (((nxt + (e * sizeof(INT)))) # Int |-> ((Znth e ns (0 : Int))))
  ** (intArray.missing_i nxt e (0 : Int) (2 * m) ns)
  ** (intArray.full color (n + 1) cs)
  ** (intArray.full wt (2 * m) ws)
  ** (intArray.full «to» (2 * m) ts)
  ** (intArray.full comment_u m comment_sources)
  ** (intArray.full comment_v m comment_targets)
  ** (intArray.full comment_diff m comment_kinds)
  ** (intArray.full head (n + 1) hs)
  ** (intArray.full stack_ (n + 1) ks)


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
  proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3 (programVariables := programVariables)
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
  proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_27 : solver_partial_solve_wit_27 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_28 : solver_partial_solve_wit_28 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_29 : solver_partial_solve_wit_29 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_30 : solver_partial_solve_wit_30 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_31 : solver_partial_solve_wit_31 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_32 : solver_partial_solve_wit_32 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_33 : solver_partial_solve_wit_33 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_34 : solver_partial_solve_wit_34 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_35 : solver_partial_solve_wit_35 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_36 : solver_partial_solve_wit_36 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_37 : solver_partial_solve_wit_37 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_38 : solver_partial_solve_wit_38 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_39 : solver_partial_solve_wit_39 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_40 : solver_partial_solve_wit_40 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_41 : solver_partial_solve_wit_41 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_3 : solver_entail_wit_11_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_4 : solver_entail_wit_11_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_13 : solver_entail_wit_13 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_15 : solver_entail_wit_15 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_goal
