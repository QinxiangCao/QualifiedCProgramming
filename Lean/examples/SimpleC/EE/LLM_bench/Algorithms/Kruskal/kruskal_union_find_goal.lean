import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program
import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program
import MonadLib.StateRelMonad.safeexec_lib
import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program
open SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program
open MonadLib MonadLib.StateRelMonad
open KruskalUnionFind
open SumLib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance kruskal_union_find_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def swap_int_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (a : Int) (b : Int) ,
  ((a) # Int |-> (y))
  ** ((b) # Int |-> (x))
|--
  ((a) # Int |-> (y))
  ** ((b) # Int |-> (x))

noncomputable def swap_edge_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : (i ≠ j)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Int) (l_u)) = n)) (PreH8 : (((@Zlength Int) (l_v)) = n)) (PreH9 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ (((@Zlength Int) (l_u)) = n) ” &&
  “ (((@Zlength Int) (l_v)) = n) ” &&
  “ (((@Zlength Int) (l_w)) = n) ”
  &&  (intArray.seg u (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_u)))
  ** (intArray.seg u j n ((@sublist Int) (j) (n) (l_u)))
  ** (intArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
) ∨
(
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : (i ≠ j)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Int) (l_u)) = n)) (PreH8 : (((@Zlength Int) (l_v)) = n)) (PreH9 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  (intArray.seg u (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_u)))
  ** (intArray.seg u j n ((@sublist Int) (j) (n) (l_u)))
  ** (intArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
)

noncomputable def swap_edge_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : (i ≠ j)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Int) (l_u)) = n)) (PreH8 : (((@Zlength Int) (l_v)) = n)) (PreH9 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  (intArray.seg u (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_u)))
  ** (intArray.seg u j n ((@sublist Int) (j) (n) (l_u)))
  ** (intArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))

noncomputable def swap_edge_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i >= j)) (PreH2 : (i ≠ j)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Int) (l_u)) = n)) (PreH8 : (((@Zlength Int) (l_v)) = n)) (PreH9 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  “ ((0 : Int) <= j) ” &&
  “ (j < i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (l_u)) = n) ” &&
  “ (((@Zlength Int) (l_v)) = n) ” &&
  “ (((@Zlength Int) (l_w)) = n) ”
  &&  (intArray.seg u (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_u)))
  ** (intArray.seg u i n ((@sublist Int) (i) (n) (l_u)))
  ** (intArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
) ∨
(
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i >= j)) (PreH2 : (i ≠ j)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Int) (l_u)) = n)) (PreH8 : (((@Zlength Int) (l_v)) = n)) (PreH9 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  (intArray.seg u (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_u)))
  ** (intArray.seg u i n ((@sublist Int) (i) (n) (l_u)))
  ** (intArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
)

noncomputable def swap_edge_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i >= j)) (PreH2 : (i ≠ j)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Int) (l_u)) = n)) (PreH8 : (((@Zlength Int) (l_v)) = n)) (PreH9 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  (intArray.seg u (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_u)))
  ** (intArray.seg u i n ((@sublist Int) (i) (n) (l_u)))
  ** (intArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))

noncomputable def swap_edge_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg w j n ((@replace_Znth Int) ((j - j)) ((Znth i l_w (0 : Int))) (((@sublist Int) (j) (n) (l_w)))))
  ** (intArray.full w j ((@replace_Znth Int) (i) ((Znth j l_w (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_w)))))
  ** (intArray.seg v j n ((@replace_Znth Int) ((j - j)) ((Znth i l_v (0 : Int))) (((@sublist Int) (j) (n) (l_v)))))
  ** (intArray.full v j ((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_v)))))
  ** (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
|--
  “ (((@Zlength Int) (l_u)) = n) ” &&
  “ (((@Zlength Int) (l_v)) = n) ” &&
  “ (((@Zlength Int) (l_w)) = n) ”
  &&  (intArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (l_u)))))
  ** (intArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (l_v)))))
  ** (intArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w (0 : Int))) (l_w)))))
) ∨
(
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg w j n ((@replace_Znth Int) ((j - j)) ((Znth i l_w (0 : Int))) (((@sublist Int) (j) (n) (l_w)))))
  ** (intArray.full w j ((@replace_Znth Int) (i) ((Znth j l_w (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_w)))))
  ** (intArray.seg v j n ((@replace_Znth Int) ((j - j)) ((Znth i l_v (0 : Int))) (((@sublist Int) (j) (n) (l_v)))))
  ** (intArray.full v j ((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_v)))))
  ** (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
|--
  (intArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (l_u)))))
  ** (intArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (l_v)))))
  ** (intArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w (0 : Int))) (l_w)))))
)

noncomputable def swap_edge_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg w j n ((@replace_Znth Int) ((j - j)) ((Znth i l_w (0 : Int))) (((@sublist Int) (j) (n) (l_w)))))
  ** (intArray.full w j ((@replace_Znth Int) (i) ((Znth j l_w (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_w)))))
  ** (intArray.seg v j n ((@replace_Znth Int) ((j - j)) ((Znth i l_v (0 : Int))) (((@sublist Int) (j) (n) (l_v)))))
  ** (intArray.full v j ((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_v)))))
  ** (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
|--
  (intArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (l_u)))))
  ** (intArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (l_v)))))
  ** (intArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w (0 : Int))) (l_w)))))

noncomputable def swap_edge_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg w i n ((@replace_Znth Int) ((i - i)) ((Znth j l_w (0 : Int))) (((@sublist Int) (i) (n) (l_w)))))
  ** (intArray.full w i ((@replace_Znth Int) (j) ((Znth i l_w (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_w)))))
  ** (intArray.seg v i n ((@replace_Znth Int) ((i - i)) ((Znth j l_v (0 : Int))) (((@sublist Int) (i) (n) (l_v)))))
  ** (intArray.full v i ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_v)))))
  ** (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
|--
  “ (((@Zlength Int) (l_u)) = n) ” &&
  “ (((@Zlength Int) (l_v)) = n) ” &&
  “ (((@Zlength Int) (l_w)) = n) ”
  &&  (intArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (l_u)))))
  ** (intArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (l_v)))))
  ** (intArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w (0 : Int))) (l_w)))))
) ∨
(
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg w i n ((@replace_Znth Int) ((i - i)) ((Znth j l_w (0 : Int))) (((@sublist Int) (i) (n) (l_w)))))
  ** (intArray.full w i ((@replace_Znth Int) (j) ((Znth i l_w (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_w)))))
  ** (intArray.seg v i n ((@replace_Znth Int) ((i - i)) ((Znth j l_v (0 : Int))) (((@sublist Int) (i) (n) (l_v)))))
  ** (intArray.full v i ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_v)))))
  ** (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
|--
  (intArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (l_u)))))
  ** (intArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (l_v)))))
  ** (intArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w (0 : Int))) (l_w)))))
)

noncomputable def swap_edge_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg w i n ((@replace_Znth Int) ((i - i)) ((Znth j l_w (0 : Int))) (((@sublist Int) (i) (n) (l_w)))))
  ** (intArray.full w i ((@replace_Znth Int) (j) ((Znth i l_w (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_w)))))
  ** (intArray.seg v i n ((@replace_Znth Int) ((i - i)) ((Znth j l_v (0 : Int))) (((@sublist Int) (i) (n) (l_v)))))
  ** (intArray.full v i ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_v)))))
  ** (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
|--
  (intArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (l_u)))))
  ** (intArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (l_v)))))
  ** (intArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w (0 : Int))) (l_w)))))

noncomputable def swap_edge_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i = j)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < n)) (PreH6 : (((@Zlength Int) (l_u)) = n)) (PreH7 : (((@Zlength Int) (l_v)) = n)) (PreH8 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  “ (((@Zlength Int) (l_u)) = n) ” &&
  “ (((@Zlength Int) (l_v)) = n) ” &&
  “ (((@Zlength Int) (l_w)) = n) ”
  &&  (intArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (l_u)))))
  ** (intArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (l_v)))))
  ** (intArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w (0 : Int))) (l_w)))))
) ∨
(
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (i = j)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < n)) (PreH6 : (((@Zlength Int) (l_u)) = n)) (PreH7 : (((@Zlength Int) (l_v)) = n)) (PreH8 : (((@Zlength Int) (l_w)) = n)) ,
  TT && emp 
|--
  “ (l_u = ((@replace_Znth Int) (i) ((Znth i l_u (0 : Int))) (((@replace_Znth Int) (i) ((Znth i l_u (0 : Int))) (l_u))))) ” &&
  “ (l_v = ((@replace_Znth Int) (i) ((Znth i l_v (0 : Int))) (((@replace_Znth Int) (i) ((Znth i l_v (0 : Int))) (l_v))))) ” &&
  “ (l_w = ((@replace_Znth Int) (i) ((Znth i l_w (0 : Int))) (((@replace_Znth Int) (i) ((Znth i l_w (0 : Int))) (l_w))))) ”
  &&  emp
)

noncomputable def swap_edge_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (i = j)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < n)) (PreH6 : (((@Zlength Int) (l_u)) = n)) (PreH7 : (((@Zlength Int) (l_v)) = n)) (PreH8 : (((@Zlength Int) (l_w)) = n)) ,
  (l_u = ((@replace_Znth Int) (i) ((Znth i l_u (0 : Int))) (((@replace_Znth Int) (i) ((Znth i l_u (0 : Int))) (l_u)))))

noncomputable def swap_edge_return_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (i = j)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < n)) (PreH6 : (((@Zlength Int) (l_u)) = n)) (PreH7 : (((@Zlength Int) (l_v)) = n)) (PreH8 : (((@Zlength Int) (l_w)) = n)) ,
  (l_v = ((@replace_Znth Int) (i) ((Znth i l_v (0 : Int))) (((@replace_Znth Int) (i) ((Znth i l_v (0 : Int))) (l_v)))))

noncomputable def swap_edge_return_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (i = j)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < n)) (PreH6 : (((@Zlength Int) (l_u)) = n)) (PreH7 : (((@Zlength Int) (l_v)) = n)) (PreH8 : (((@Zlength Int) (l_w)) = n)) ,
  (l_w = ((@replace_Znth Int) (i) ((Znth i l_w (0 : Int))) (((@replace_Znth Int) (i) ((Znth i l_w (0 : Int))) (l_w)))))

noncomputable def swap_edge_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg u (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_u)))
  ** (intArray.seg u j n ((@sublist Int) (j) (n) (l_u)))
  ** (intArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth i l_u (0 : Int)) = (Znth (i - (0 : Int)) ((@sublist Int) ((0 : Int)) (j) (l_u)) (0 : Int))) ” &&
  “ ((Znth j l_u (0 : Int)) = (Znth (j - j) ((@sublist Int) (j) (n) (l_u)) (0 : Int))) ”
) ∨
(
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg u (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_u)))
  ** (intArray.seg u j n ((@sublist Int) (j) (n) (l_u)))
  ** (intArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth j l_u (0 : Int)) = (Znth (j - j) ((@sublist Int) (j) (n) (l_u)) (0 : Int))) ” &&
  “ ((Znth i l_u (0 : Int)) = (Znth (i - (0 : Int)) ((@sublist Int) ((0 : Int)) (j) (l_u)) (0 : Int))) ”
)

noncomputable def swap_edge_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg u (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_u)))
  ** (intArray.seg u j n ((@sublist Int) (j) (n) (l_u)))
  ** (intArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth j l_u (0 : Int)) = (Znth (j - j) ((@sublist Int) (j) (n) (l_u)) (0 : Int))) ”

noncomputable def swap_edge_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg u (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_u)))
  ** (intArray.seg u j n ((@sublist Int) (j) (n) (l_u)))
  ** (intArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth i l_u (0 : Int)) = (Znth (i - (0 : Int)) ((@sublist Int) ((0 : Int)) (j) (l_u)) (0 : Int))) ”

noncomputable def swap_edge_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg u (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_u)))
  ** (intArray.seg u j n ((@sublist Int) (j) (n) (l_u)))
  ** (intArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ (((@Zlength Int) (l_u)) = n) ” &&
  “ (((@Zlength Int) (l_v)) = n) ” &&
  “ (((@Zlength Int) (l_w)) = n) ”
  &&  (((u + (i * sizeof(INT)))) # Int |-> ((Znth i l_u (0 : Int))))
  ** (((u + (j * sizeof(INT)))) # Int |-> ((Znth j l_u (0 : Int))))
  ** (intArray.missing_i u j j n ((@sublist Int) (j) (n) (l_u)))
  ** (intArray.missing_i u i (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_u)))
  ** (intArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))

noncomputable def swap_edge_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  swap_edge_partial_solve_wit_1_pure (programVariables := programVariables) -> swap_edge_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def swap_edge_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth i l_v (0 : Int)) = (Znth (i - (0 : Int)) ((@sublist Int) ((0 : Int)) (j) (l_v)) (0 : Int))) ” &&
  “ ((Znth j l_v (0 : Int)) = (Znth (j - j) ((@sublist Int) (j) (n) (l_v)) (0 : Int))) ”
) ∨
(
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth j l_v (0 : Int)) = (Znth (j - j) ((@sublist Int) (j) (n) (l_v)) (0 : Int))) ” &&
  “ ((Znth i l_v (0 : Int)) = (Znth (i - (0 : Int)) ((@sublist Int) ((0 : Int)) (j) (l_v)) (0 : Int))) ”
)

noncomputable def swap_edge_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth j l_v (0 : Int)) = (Znth (j - j) ((@sublist Int) (j) (n) (l_v)) (0 : Int))) ”

noncomputable def swap_edge_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth i l_v (0 : Int)) = (Znth (i - (0 : Int)) ((@sublist Int) ((0 : Int)) (j) (l_v)) (0 : Int))) ”

noncomputable def swap_edge_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
  ** (intArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ (((@Zlength Int) (l_u)) = n) ” &&
  “ (((@Zlength Int) (l_v)) = n) ” &&
  “ (((@Zlength Int) (l_w)) = n) ”
  &&  (((v + (i * sizeof(INT)))) # Int |-> ((Znth i l_v (0 : Int))))
  ** (((v + (j * sizeof(INT)))) # Int |-> ((Znth j l_v (0 : Int))))
  ** (intArray.missing_i v j j n ((@sublist Int) (j) (n) (l_v)))
  ** (intArray.missing_i v i (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))

noncomputable def swap_edge_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  swap_edge_partial_solve_wit_2_pure (programVariables := programVariables) -> swap_edge_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def swap_edge_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg v j n ((@replace_Znth Int) ((j - j)) ((Znth i l_v (0 : Int))) (((@sublist Int) (j) (n) (l_v)))))
  ** (intArray.full v j ((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_v)))))
  ** (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth i l_w (0 : Int)) = (Znth (i - (0 : Int)) ((@sublist Int) ((0 : Int)) (j) (l_w)) (0 : Int))) ” &&
  “ ((Znth j l_w (0 : Int)) = (Znth (j - j) ((@sublist Int) (j) (n) (l_w)) (0 : Int))) ”
) ∨
(
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg v j n ((@replace_Znth Int) ((j - j)) ((Znth i l_v (0 : Int))) (((@sublist Int) (j) (n) (l_v)))))
  ** (intArray.full v j ((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_v)))))
  ** (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth j l_w (0 : Int)) = (Znth (j - j) ((@sublist Int) (j) (n) (l_w)) (0 : Int))) ” &&
  “ ((Znth i l_w (0 : Int)) = (Znth (i - (0 : Int)) ((@sublist Int) ((0 : Int)) (j) (l_w)) (0 : Int))) ”
)

noncomputable def swap_edge_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg v j n ((@replace_Znth Int) ((j - j)) ((Znth i l_v (0 : Int))) (((@sublist Int) (j) (n) (l_v)))))
  ** (intArray.full v j ((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_v)))))
  ** (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth j l_w (0 : Int)) = (Znth (j - j) ((@sublist Int) (j) (n) (l_w)) (0 : Int))) ”

noncomputable def swap_edge_partial_solve_wit_3_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg v j n ((@replace_Znth Int) ((j - j)) ((Znth i l_v (0 : Int))) (((@sublist Int) (j) (n) (l_v)))))
  ** (intArray.full v j ((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_v)))))
  ** (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth i l_w (0 : Int)) = (Znth (i - (0 : Int)) ((@sublist Int) ((0 : Int)) (j) (l_w)) (0 : Int))) ”

noncomputable def swap_edge_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg v j n ((@replace_Znth Int) ((j - j)) ((Znth i l_v (0 : Int))) (((@sublist Int) (j) (n) (l_v)))))
  ** (intArray.full v j ((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_v)))))
  ** (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
  ** (intArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ (((@Zlength Int) (l_u)) = n) ” &&
  “ (((@Zlength Int) (l_v)) = n) ” &&
  “ (((@Zlength Int) (l_w)) = n) ”
  &&  (((w + (i * sizeof(INT)))) # Int |-> ((Znth i l_w (0 : Int))))
  ** (((w + (j * sizeof(INT)))) # Int |-> ((Znth j l_w (0 : Int))))
  ** (intArray.missing_i w j j n ((@sublist Int) (j) (n) (l_w)))
  ** (intArray.missing_i w i (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (intArray.seg v j n ((@replace_Znth Int) ((j - j)) ((Znth i l_v (0 : Int))) (((@sublist Int) (j) (n) (l_v)))))
  ** (intArray.full v j ((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_v)))))
  ** (intArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (intArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))

noncomputable def swap_edge_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  swap_edge_partial_solve_wit_3_pure (programVariables := programVariables) -> swap_edge_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def swap_edge_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg u (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_u)))
  ** (intArray.seg u i n ((@sublist Int) (i) (n) (l_u)))
  ** (intArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth j l_u (0 : Int)) = (Znth (j - (0 : Int)) ((@sublist Int) ((0 : Int)) (i) (l_u)) (0 : Int))) ” &&
  “ ((Znth i l_u (0 : Int)) = (Znth (i - i) ((@sublist Int) (i) (n) (l_u)) (0 : Int))) ”
) ∨
(
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg u (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_u)))
  ** (intArray.seg u i n ((@sublist Int) (i) (n) (l_u)))
  ** (intArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth i l_u (0 : Int)) = (Znth (i - i) ((@sublist Int) (i) (n) (l_u)) (0 : Int))) ” &&
  “ ((Znth j l_u (0 : Int)) = (Znth (j - (0 : Int)) ((@sublist Int) ((0 : Int)) (i) (l_u)) (0 : Int))) ”
)

noncomputable def swap_edge_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg u (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_u)))
  ** (intArray.seg u i n ((@sublist Int) (i) (n) (l_u)))
  ** (intArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth i l_u (0 : Int)) = (Znth (i - i) ((@sublist Int) (i) (n) (l_u)) (0 : Int))) ”

noncomputable def swap_edge_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg u (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_u)))
  ** (intArray.seg u i n ((@sublist Int) (i) (n) (l_u)))
  ** (intArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth j l_u (0 : Int)) = (Znth (j - (0 : Int)) ((@sublist Int) ((0 : Int)) (i) (l_u)) (0 : Int))) ”

noncomputable def swap_edge_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg u (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_u)))
  ** (intArray.seg u i n ((@sublist Int) (i) (n) (l_u)))
  ** (intArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((0 : Int) <= j) ” &&
  “ (j < i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (l_u)) = n) ” &&
  “ (((@Zlength Int) (l_v)) = n) ” &&
  “ (((@Zlength Int) (l_w)) = n) ”
  &&  (((u + (i * sizeof(INT)))) # Int |-> ((Znth i l_u (0 : Int))))
  ** (((u + (j * sizeof(INT)))) # Int |-> ((Znth j l_u (0 : Int))))
  ** (intArray.missing_i u i i n ((@sublist Int) (i) (n) (l_u)))
  ** (intArray.missing_i u j (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_u)))
  ** (intArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))

noncomputable def swap_edge_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  swap_edge_partial_solve_wit_4_pure (programVariables := programVariables) -> swap_edge_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def swap_edge_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth j l_v (0 : Int)) = (Znth (j - (0 : Int)) ((@sublist Int) ((0 : Int)) (i) (l_v)) (0 : Int))) ” &&
  “ ((Znth i l_v (0 : Int)) = (Znth (i - i) ((@sublist Int) (i) (n) (l_v)) (0 : Int))) ”
) ∨
(
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth i l_v (0 : Int)) = (Znth (i - i) ((@sublist Int) (i) (n) (l_v)) (0 : Int))) ” &&
  “ ((Znth j l_v (0 : Int)) = (Znth (j - (0 : Int)) ((@sublist Int) ((0 : Int)) (i) (l_v)) (0 : Int))) ”
)

noncomputable def swap_edge_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth i l_v (0 : Int)) = (Znth (i - i) ((@sublist Int) (i) (n) (l_v)) (0 : Int))) ”

noncomputable def swap_edge_partial_solve_wit_5_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth j l_v (0 : Int)) = (Znth (j - (0 : Int)) ((@sublist Int) ((0 : Int)) (i) (l_v)) (0 : Int))) ”

noncomputable def swap_edge_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
  ** (intArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((0 : Int) <= j) ” &&
  “ (j < i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (l_u)) = n) ” &&
  “ (((@Zlength Int) (l_v)) = n) ” &&
  “ (((@Zlength Int) (l_w)) = n) ”
  &&  (((v + (i * sizeof(INT)))) # Int |-> ((Znth i l_v (0 : Int))))
  ** (((v + (j * sizeof(INT)))) # Int |-> ((Znth j l_v (0 : Int))))
  ** (intArray.missing_i v i i n ((@sublist Int) (i) (n) (l_v)))
  ** (intArray.missing_i v j (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))

noncomputable def swap_edge_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  swap_edge_partial_solve_wit_5_pure (programVariables := programVariables) -> swap_edge_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def swap_edge_partial_solve_wit_6_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg v i n ((@replace_Znth Int) ((i - i)) ((Znth j l_v (0 : Int))) (((@sublist Int) (i) (n) (l_v)))))
  ** (intArray.full v i ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_v)))))
  ** (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth j l_w (0 : Int)) = (Znth (j - (0 : Int)) ((@sublist Int) ((0 : Int)) (i) (l_w)) (0 : Int))) ” &&
  “ ((Znth i l_w (0 : Int)) = (Znth (i - i) ((@sublist Int) (i) (n) (l_w)) (0 : Int))) ”
) ∨
(
forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg v i n ((@replace_Znth Int) ((i - i)) ((Znth j l_v (0 : Int))) (((@sublist Int) (i) (n) (l_v)))))
  ** (intArray.full v i ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_v)))))
  ** (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth i l_w (0 : Int)) = (Znth (i - i) ((@sublist Int) (i) (n) (l_w)) (0 : Int))) ” &&
  “ ((Znth j l_w (0 : Int)) = (Znth (j - (0 : Int)) ((@sublist Int) ((0 : Int)) (i) (l_w)) (0 : Int))) ”
)

noncomputable def swap_edge_partial_solve_wit_6_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg v i n ((@replace_Znth Int) ((i - i)) ((Znth j l_v (0 : Int))) (((@sublist Int) (i) (n) (l_v)))))
  ** (intArray.full v i ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_v)))))
  ** (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth i l_w (0 : Int)) = (Znth (i - i) ((@sublist Int) (i) (n) (l_w)) (0 : Int))) ”

noncomputable def swap_edge_partial_solve_wit_6_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (l_u)) = n)) (PreH9 : (((@Zlength Int) (l_v)) = n)) (PreH10 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg v i n ((@replace_Znth Int) ((i - i)) ((Znth j l_v (0 : Int))) (((@sublist Int) (i) (n) (l_v)))))
  ** (intArray.full v i ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_v)))))
  ** (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth j l_w (0 : Int)) = (Znth (j - (0 : Int)) ((@sublist Int) ((0 : Int)) (i) (l_w)) (0 : Int))) ”

noncomputable def swap_edge_partial_solve_wit_6_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Int) (l_u)) = n)) (PreH5 : (((@Zlength Int) (l_v)) = n)) (PreH6 : (((@Zlength Int) (l_w)) = n)) ,
  (intArray.seg v i n ((@replace_Znth Int) ((i - i)) ((Znth j l_v (0 : Int))) (((@sublist Int) (i) (n) (l_v)))))
  ** (intArray.full v i ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_v)))))
  ** (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
  ** (intArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((0 : Int) <= j) ” &&
  “ (j < i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (l_u)) = n) ” &&
  “ (((@Zlength Int) (l_v)) = n) ” &&
  “ (((@Zlength Int) (l_w)) = n) ”
  &&  (((w + (i * sizeof(INT)))) # Int |-> ((Znth i l_w (0 : Int))))
  ** (((w + (j * sizeof(INT)))) # Int |-> ((Znth j l_w (0 : Int))))
  ** (intArray.missing_i w i i n ((@sublist Int) (i) (n) (l_w)))
  ** (intArray.missing_i w j (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (intArray.seg v i n ((@replace_Znth Int) ((i - i)) ((Znth j l_v (0 : Int))) (((@sublist Int) (i) (n) (l_v)))))
  ** (intArray.full v i ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_v)))))
  ** (intArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (intArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))

noncomputable def swap_edge_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  swap_edge_partial_solve_wit_6_pure (programVariables := programVariables) -> swap_edge_partial_solve_wit_6_aux (programVariables := programVariables)

noncomputable def partitionByWeight_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (l_u1)) = n)) (PreH2 : (((@Zlength Int) (l_v1)) = n)) (PreH3 : (((@Zlength Int) (l_w1)) = n)) (PreH4 : ((Znth j l_w1 (0 : Int)) < pivot_w)) (PreH5 : (j < right)) (PreH6 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) (PreH12 : (left <= i)) (PreH13 : (i <= j)) (PreH14 : (j <= right)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH16 : (Permutation edge_order edge_order1)) (PreH17 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH18 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH19 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH20 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u1 (0 : Int))) (l_u1)))))
  ** (intArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v1 (0 : Int))) (l_v1)))))
  ** (intArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w1 (0 : Int))) (l_w1)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partitionByWeight_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (l_u1)) = n)) (PreH2 : (((@Zlength Int) (l_v1)) = n)) (PreH3 : (((@Zlength Int) (l_w1)) = n)) (PreH4 : ((Znth j l_w1 (0 : Int)) < pivot_w)) (PreH5 : (j < right)) (PreH6 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) (PreH12 : (left <= i)) (PreH13 : (i <= j)) (PreH14 : (j <= right)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH16 : (Permutation edge_order edge_order1)) (PreH17 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH18 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH19 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH20 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u1 (0 : Int))) (l_u1)))))
  ** (intArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v1 (0 : Int))) (l_v1)))))
  ** (intArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w1 (0 : Int))) (l_w1)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partitionByWeight_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (l_u1)) = n)) (PreH2 : (((@Zlength Int) (l_v1)) = n)) (PreH3 : (((@Zlength Int) (l_w1)) = n)) (PreH4 : ((Znth j l_w1 (0 : Int)) < pivot_w)) (PreH5 : (j < right)) (PreH6 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) (PreH12 : (left <= i)) (PreH13 : (i <= j)) (PreH14 : (j <= right)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH16 : (Permutation edge_order edge_order1)) (PreH17 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH18 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH19 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH20 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u1 (0 : Int))) (l_u1)))))
  ** (intArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v1 (0 : Int))) (l_v1)))))
  ** (intArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w1 (0 : Int))) (l_w1)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def partitionByWeight_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (l_u1)) = n)) (PreH2 : (((@Zlength Int) (l_v1)) = n)) (PreH3 : (((@Zlength Int) (l_w1)) = n)) (PreH4 : ((Znth j l_w1 (0 : Int)) < pivot_w)) (PreH5 : (j < right)) (PreH6 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) (PreH12 : (left <= i)) (PreH13 : (i <= j)) (PreH14 : (j <= right)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH16 : (Permutation edge_order edge_order1)) (PreH17 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH18 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH19 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH20 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u1 (0 : Int))) (l_u1)))))
  ** (intArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v1 (0 : Int))) (l_v1)))))
  ** (intArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w1 (0 : Int))) (l_w1)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partitionByWeight_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l_w1 (0 : Int)) >= pivot_w)) (PreH2 : (j < right)) (PreH3 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (left <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= right)) (PreH12 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH13 : (Permutation edge_order edge_order1)) (PreH14 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH15 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH16 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH17 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full w n l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def partitionByWeight_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l_w1 (0 : Int)) >= pivot_w)) (PreH2 : (j < right)) (PreH3 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (left <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= right)) (PreH12 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH13 : (Permutation edge_order edge_order1)) (PreH14 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH15 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH16 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH17 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full w n l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partitionByWeight_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= left)) (PreH4 : (left <= right)) (PreH5 : (right < n)) (PreH6 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  ((( &( "j" ) )) # Int |-> (left))
  ** ((( &( "i" ) )) # Int |-> (left))
  ** (intArray.full w n l_w)
  ** ((( &( "pivot_w" ) )) # Int |-> ((Znth right l_w (0 : Int))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full u n l_u)
  ** (intArray.full v n l_v)
|--
  EX l_u1 : (List Int), EX l_v1 : (List Int), EX l_w1 : (List Int), EX edge_order1 : (List Int), EX pivot_w : Int, EX i : Int, EX j : Int,
  “ (pivot_w = (Znth right l_w (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (left <= i) ” &&
  “ (i <= j) ” &&
  “ (j <= right) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right) ” &&
  “ forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w)) ” &&
  “ forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int)))) ” &&
  “ ((Znth right l_w1 (0 : Int)) = pivot_w) ”
  &&  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (left : Int) (right : Int) ,
forall (PreH1 : (((@Zlength Int) (l_v)) = n)) (PreH2 : (((@Zlength Int) (l_u)) = n)) (PreH3 : (((@Zlength Int) (l_w)) = n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  TT && emp 
|--
  EX edge_order1 : (List Int),
  “ (left <= left) ” &&
  “ (left <= left) ” &&
  “ (edge_arrays_ordered_by ((@Zlength Int) (l_v)) orig_u orig_v orig_w l_u l_v l_w edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u l_v l_w edge_order1 left right) ” &&
  “ forall (k : Int), (((left <= k) ∧ (k < left)) -> ((Znth k l_w (0 : Int)) < (Znth right l_w (0 : Int)))) ” &&
  “ forall (k : Int), (((left <= k) ∧ (k < left)) -> ((Znth right l_w (0 : Int)) <= (Znth k l_w (0 : Int)))) ”
  &&  emp
)

noncomputable def partitionByWeight_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (l_u1)) = n)) (PreH2 : (((@Zlength Int) (l_v1)) = n)) (PreH3 : (((@Zlength Int) (l_w1)) = n)) (PreH4 : ((Znth j l_w1 (0 : Int)) < pivot_w)) (PreH5 : (j < right)) (PreH6 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) (PreH12 : (left <= i)) (PreH13 : (i <= j)) (PreH14 : (j <= right)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH16 : (Permutation edge_order edge_order1)) (PreH17 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH18 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH19 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH20 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u1 (0 : Int))) (l_u1)))))
  ** (intArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v1 (0 : Int))) (l_v1)))))
  ** (intArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w1 (0 : Int))) (l_w1)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
|--
  EX l_u1_2 : (List Int), EX l_v1_2 : (List Int), EX l_w1_2 : (List Int), EX edge_order1_2 : (List Int), EX pivot_w_2 : Int, EX i_2 : Int, EX j_2 : Int,
  “ (pivot_w_2 = (Znth right l_w (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (left <= i_2) ” &&
  “ (i_2 <= j_2) ” &&
  “ (j_2 <= right) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2) ” &&
  “ (Permutation edge_order edge_order1_2) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left right) ” &&
  “ forall (k : Int), (((left <= k) ∧ (k < i_2)) -> ((Znth k l_w1_2 (0 : Int)) < pivot_w_2)) ” &&
  “ forall (k : Int), (((i_2 <= k) ∧ (k < j_2)) -> (pivot_w_2 <= (Znth k l_w1_2 (0 : Int)))) ” &&
  “ ((Znth right l_w1_2 (0 : Int)) = pivot_w_2) ”
  &&  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w_2))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** (intArray.full u n l_u1_2)
  ** (intArray.full v n l_v1_2)
  ** (intArray.full w n l_w1_2)
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w1 (0 : Int))) (l_w1)))))) = n)) (PreH2 : (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth i l_v1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v1 (0 : Int))) (l_v1)))))) = n)) (PreH3 : (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth i l_u1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u1 (0 : Int))) (l_u1)))))) = n)) (PreH4 : (((@Zlength Int) (l_u1)) = n)) (PreH5 : (((@Zlength Int) (l_v1)) = n)) (PreH6 : (((@Zlength Int) (l_w1)) = n)) (PreH7 : ((Znth j l_w1 (0 : Int)) < pivot_w)) (PreH8 : (j < right)) (PreH9 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((0 : Int) <= left)) (PreH13 : (left <= right)) (PreH14 : (right < n)) (PreH15 : (left <= i)) (PreH16 : (i <= j)) (PreH17 : (j <= right)) (PreH18 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH19 : (Permutation edge_order edge_order1)) (PreH20 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH21 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH22 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH23 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  TT && emp 
|--
  EX edge_order1_2 : (List Int),
  “ (left <= (i + 1)) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= right) ” &&
  “ (edge_arrays_ordered_by ((@Zlength Int) (((@replace_Znth Int) (j) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w1 (0 : Int))) (l_w1)))))) orig_u orig_v orig_w ((@replace_Znth Int) (j) ((Znth i l_u1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u1 (0 : Int))) (l_u1)))) ((@replace_Znth Int) (j) ((Znth i l_v1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v1 (0 : Int))) (l_v1)))) ((@replace_Znth Int) (j) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w1 (0 : Int))) (l_w1)))) edge_order1_2) ” &&
  “ (Permutation edge_order edge_order1_2) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order ((@replace_Znth Int) (j) ((Znth i l_u1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u1 (0 : Int))) (l_u1)))) ((@replace_Znth Int) (j) ((Znth i l_v1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v1 (0 : Int))) (l_v1)))) ((@replace_Znth Int) (j) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w1 (0 : Int))) (l_w1)))) edge_order1_2 left right) ” &&
  “ forall (k : Int), (((left <= k) ∧ (k < (i + 1))) -> ((Znth k ((@replace_Znth Int) (j) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w1 (0 : Int))) (l_w1)))) (0 : Int)) < (Znth right l_w (0 : Int)))) ” &&
  “ forall (k : Int), ((((i + 1) <= k) ∧ (k < (j + 1))) -> ((Znth right l_w (0 : Int)) <= (Znth k ((@replace_Znth Int) (j) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w1 (0 : Int))) (l_w1)))) (0 : Int)))) ” &&
  “ ((Znth right ((@replace_Znth Int) (j) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w1 (0 : Int))) (l_w1)))) (0 : Int)) = (Znth right l_w (0 : Int))) ”
  &&  emp
)

noncomputable def partitionByWeight_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l_w1 (0 : Int)) >= pivot_w)) (PreH2 : (j < right)) (PreH3 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (left <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= right)) (PreH12 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH13 : (Permutation edge_order edge_order1)) (PreH14 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH15 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH16 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH17 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full w n l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
|--
  EX l_u1_2 : (List Int), EX l_v1_2 : (List Int), EX l_w1_2 : (List Int), EX edge_order1_2 : (List Int), EX pivot_w_2 : Int, EX i_2 : Int, EX j_2 : Int,
  “ (pivot_w_2 = (Znth right l_w (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (left <= i_2) ” &&
  “ (i_2 <= j_2) ” &&
  “ (j_2 <= right) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2) ” &&
  “ (Permutation edge_order edge_order1_2) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left right) ” &&
  “ forall (k : Int), (((left <= k) ∧ (k < i_2)) -> ((Znth k l_w1_2 (0 : Int)) < pivot_w_2)) ” &&
  “ forall (k : Int), (((i_2 <= k) ∧ (k < j_2)) -> (pivot_w_2 <= (Znth k l_w1_2 (0 : Int)))) ” &&
  “ ((Znth right l_w1_2 (0 : Int)) = pivot_w_2) ”
  &&  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w_2))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** (intArray.full u n l_u1_2)
  ** (intArray.full v n l_v1_2)
  ** (intArray.full w n l_w1_2)
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (l_v1)) = n)) (PreH2 : (((@Zlength Int) (l_u1)) = n)) (PreH3 : (((@Zlength Int) (l_w1)) = n)) (PreH4 : ((Znth j l_w1 (0 : Int)) >= pivot_w)) (PreH5 : (j < right)) (PreH6 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) (PreH12 : (left <= i)) (PreH13 : (i <= j)) (PreH14 : (j <= right)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH16 : (Permutation edge_order edge_order1)) (PreH17 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH18 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH19 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH20 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  TT && emp 
|--
  EX edge_order1_2 : (List Int),
  “ (i <= (j + 1)) ” &&
  “ ((j + 1) <= right) ” &&
  “ (edge_arrays_ordered_by ((@Zlength Int) (l_v1)) orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1_2) ” &&
  “ (Permutation edge_order edge_order1_2) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1_2 left right) ” &&
  “ forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < (Znth right l_w (0 : Int)))) ” &&
  “ forall (k : Int), (((i <= k) ∧ (k < (j + 1))) -> ((Znth right l_w (0 : Int)) <= (Znth k l_w1 (0 : Int)))) ” &&
  “ ((Znth right l_w1 (0 : Int)) = (Znth right l_w (0 : Int))) ”
  &&  emp
)

noncomputable def partitionByWeight_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (l_u1)) = n)) (PreH2 : (((@Zlength Int) (l_v1)) = n)) (PreH3 : (((@Zlength Int) (l_w1)) = n)) (PreH4 : (j >= right)) (PreH5 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right < n)) (PreH11 : (left <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= right)) (PreH14 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH15 : (Permutation edge_order edge_order1)) (PreH16 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH17 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH18 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH19 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full u n ((@replace_Znth Int) (right) ((Znth i l_u1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth right l_u1 (0 : Int))) (l_u1)))))
  ** (intArray.full v n ((@replace_Znth Int) (right) ((Znth i l_v1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth right l_v1 (0 : Int))) (l_v1)))))
  ** (intArray.full w n ((@replace_Znth Int) (right) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth right l_w1 (0 : Int))) (l_w1)))))
|--
  EX l_u1_2 : (List Int), EX l_v1_2 : (List Int), EX l_w1_2 : (List Int), EX edge_order1_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (left <= i) ” &&
  “ (i <= right) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2) ” &&
  “ (Permutation edge_order edge_order1_2) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left right) ” &&
  “ (edge_arrays_partitioned_by_weight_at l_w1_2 left right i) ”
  &&  (intArray.full u n l_u1_2)
  ** (intArray.full v n l_v1_2)
  ** (intArray.full w n l_w1_2)
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (l_u1)) = n)) (PreH2 : (((@Zlength Int) (l_v1)) = n)) (PreH3 : (((@Zlength Int) (l_w1)) = n)) (PreH4 : (j >= right)) (PreH5 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right < n)) (PreH11 : (left <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= right)) (PreH14 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH15 : (Permutation edge_order edge_order1)) (PreH16 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH17 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH18 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH19 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  TT && emp 
|--
  EX edge_order1_2 : (List Int),
  “ (i <= right) ” &&
  “ (edge_arrays_ordered_by ((@Zlength Int) (l_u1)) orig_u orig_v orig_w ((@replace_Znth Int) (right) ((Znth i l_u1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth right l_u1 (0 : Int))) (l_u1)))) ((@replace_Znth Int) (right) ((Znth i l_v1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth right l_v1 (0 : Int))) (l_v1)))) ((@replace_Znth Int) (right) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth right l_w1 (0 : Int))) (l_w1)))) edge_order1_2) ” &&
  “ (Permutation edge_order edge_order1_2) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order ((@replace_Znth Int) (right) ((Znth i l_u1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth right l_u1 (0 : Int))) (l_u1)))) ((@replace_Znth Int) (right) ((Znth i l_v1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth right l_v1 (0 : Int))) (l_v1)))) ((@replace_Znth Int) (right) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth right l_w1 (0 : Int))) (l_w1)))) edge_order1_2 left right) ” &&
  “ (edge_arrays_partitioned_by_weight_at ((@replace_Znth Int) (right) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth right l_w1 (0 : Int))) (l_w1)))) left right i) ”
  &&  emp
)

noncomputable def partitionByWeight_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= left)) (PreH4 : (left <= right)) (PreH5 : (right < n)) (PreH6 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order) ”
  &&  (((w + (right * sizeof(INT)))) # Int |-> ((Znth right l_w (0 : Int))))
  ** (intArray.missing_i w right (0 : Int) n l_w)
  ** (intArray.full u n l_u)
  ** (intArray.full v n l_v)

noncomputable def partitionByWeight_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < right)) (PreH2 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left <= right)) (PreH7 : (right < n)) (PreH8 : (left <= i)) (PreH9 : (i <= j)) (PreH10 : (j <= right)) (PreH11 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH12 : (Permutation edge_order edge_order1)) (PreH13 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH14 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH15 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH16 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)
|--
  “ (j < right) ” &&
  “ (pivot_w = (Znth right l_w (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (left <= i) ” &&
  “ (i <= j) ” &&
  “ (j <= right) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right) ” &&
  “ forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w)) ” &&
  “ forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int)))) ” &&
  “ ((Znth right l_w1 (0 : Int)) = pivot_w) ”
  &&  (((w + (j * sizeof(INT)))) # Int |-> ((Znth j l_w1 (0 : Int))))
  ** (intArray.missing_i w j (0 : Int) n l_w1)
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)

noncomputable def partitionByWeight_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l_w1 (0 : Int)) < pivot_w)) (PreH2 : (j < right)) (PreH3 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (left <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= right)) (PreH12 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH13 : (Permutation edge_order edge_order1)) (PreH14 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH15 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH16 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH17 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full w n l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
|--
  “ (((@Zlength Int) (l_w1)) = n) ” &&
  “ (((@Zlength Int) (l_v1)) = n) ” &&
  “ (((@Zlength Int) (l_u1)) = n) ”
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (pivot_w <= INT_MAX)) (PreH4 : (right <= INT_MAX)) (PreH5 : (left <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (pivot_w >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : ((Znth j l_w1 (0 : Int)) < pivot_w)) (PreH12 : (j < right)) (PreH13 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= INT_MAX)) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left <= right)) (PreH18 : (right < n)) (PreH19 : (left <= i)) (PreH20 : (i <= j)) (PreH21 : (j <= right)) (PreH22 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH23 : (Permutation edge_order edge_order1)) (PreH24 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH25 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH26 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH27 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full w n l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
|--
  “ (((@Zlength Int) (l_u1)) = n) ” &&
  “ (((@Zlength Int) (l_v1)) = n) ” &&
  “ (((@Zlength Int) (l_w1)) = n) ”
)

noncomputable def partitionByWeight_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (pivot_w <= INT_MAX)) (PreH4 : (right <= INT_MAX)) (PreH5 : (left <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (pivot_w >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : ((Znth j l_w1 (0 : Int)) < pivot_w)) (PreH12 : (j < right)) (PreH13 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= INT_MAX)) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left <= right)) (PreH18 : (right < n)) (PreH19 : (left <= i)) (PreH20 : (i <= j)) (PreH21 : (j <= right)) (PreH22 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH23 : (Permutation edge_order edge_order1)) (PreH24 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH25 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH26 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH27 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full w n l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
|--
  “ (((@Zlength Int) (l_u1)) = n) ”

noncomputable def partitionByWeight_partial_solve_wit_3_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (pivot_w <= INT_MAX)) (PreH4 : (right <= INT_MAX)) (PreH5 : (left <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (pivot_w >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : ((Znth j l_w1 (0 : Int)) < pivot_w)) (PreH12 : (j < right)) (PreH13 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= INT_MAX)) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left <= right)) (PreH18 : (right < n)) (PreH19 : (left <= i)) (PreH20 : (i <= j)) (PreH21 : (j <= right)) (PreH22 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH23 : (Permutation edge_order edge_order1)) (PreH24 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH25 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH26 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH27 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full w n l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
|--
  “ (((@Zlength Int) (l_v1)) = n) ”

noncomputable def partitionByWeight_partial_solve_wit_3_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (pivot_w <= INT_MAX)) (PreH4 : (right <= INT_MAX)) (PreH5 : (left <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (pivot_w >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : ((Znth j l_w1 (0 : Int)) < pivot_w)) (PreH12 : (j < right)) (PreH13 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= INT_MAX)) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left <= right)) (PreH18 : (right < n)) (PreH19 : (left <= i)) (PreH20 : (i <= j)) (PreH21 : (j <= right)) (PreH22 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH23 : (Permutation edge_order edge_order1)) (PreH24 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH25 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH26 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH27 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full w n l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
|--
  “ (((@Zlength Int) (l_w1)) = n) ”

noncomputable def partitionByWeight_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l_w1 (0 : Int)) < pivot_w)) (PreH2 : (j < right)) (PreH3 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (left <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= right)) (PreH12 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH13 : (Permutation edge_order edge_order1)) (PreH14 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH15 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH16 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH17 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full w n l_w1)
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (((@Zlength Int) (l_u1)) = n) ” &&
  “ (((@Zlength Int) (l_v1)) = n) ” &&
  “ (((@Zlength Int) (l_w1)) = n) ” &&
  “ ((Znth j l_w1 (0 : Int)) < pivot_w) ” &&
  “ (j < right) ” &&
  “ (pivot_w = (Znth right l_w (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (left <= i) ” &&
  “ (i <= j) ” &&
  “ (j <= right) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right) ” &&
  “ forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w)) ” &&
  “ forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int)))) ” &&
  “ ((Znth right l_w1 (0 : Int)) = pivot_w) ”
  &&  (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)

noncomputable def partitionByWeight_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  partitionByWeight_partial_solve_wit_3_pure (programVariables := programVariables) -> partitionByWeight_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def partitionByWeight_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= right)) (PreH2 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left <= right)) (PreH7 : (right < n)) (PreH8 : (left <= i)) (PreH9 : (i <= j)) (PreH10 : (j <= right)) (PreH11 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH12 : (Permutation edge_order edge_order1)) (PreH13 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH14 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH15 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH16 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)
|--
  “ (((@Zlength Int) (l_w1)) = n) ” &&
  “ (((@Zlength Int) (l_v1)) = n) ” &&
  “ (((@Zlength Int) (l_u1)) = n) ”
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (pivot_w <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (pivot_w >= INT_MIN)) (PreH7 : (right >= INT_MIN)) (PreH8 : (left >= INT_MIN)) (PreH9 : (j >= right)) (PreH10 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)) (PreH16 : (left <= i)) (PreH17 : (i <= j)) (PreH18 : (j <= right)) (PreH19 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH20 : (Permutation edge_order edge_order1)) (PreH21 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH22 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH23 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH24 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)
|--
  “ (((@Zlength Int) (l_u1)) = n) ” &&
  “ (((@Zlength Int) (l_v1)) = n) ” &&
  “ (((@Zlength Int) (l_w1)) = n) ”
)

noncomputable def partitionByWeight_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (pivot_w <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (pivot_w >= INT_MIN)) (PreH7 : (right >= INT_MIN)) (PreH8 : (left >= INT_MIN)) (PreH9 : (j >= right)) (PreH10 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)) (PreH16 : (left <= i)) (PreH17 : (i <= j)) (PreH18 : (j <= right)) (PreH19 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH20 : (Permutation edge_order edge_order1)) (PreH21 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH22 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH23 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH24 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)
|--
  “ (((@Zlength Int) (l_u1)) = n) ”

noncomputable def partitionByWeight_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (pivot_w <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (pivot_w >= INT_MIN)) (PreH7 : (right >= INT_MIN)) (PreH8 : (left >= INT_MIN)) (PreH9 : (j >= right)) (PreH10 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)) (PreH16 : (left <= i)) (PreH17 : (i <= j)) (PreH18 : (j <= right)) (PreH19 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH20 : (Permutation edge_order edge_order1)) (PreH21 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH22 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH23 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH24 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)
|--
  “ (((@Zlength Int) (l_v1)) = n) ”

noncomputable def partitionByWeight_partial_solve_wit_4_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (pivot_w <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (pivot_w >= INT_MIN)) (PreH7 : (right >= INT_MIN)) (PreH8 : (left >= INT_MIN)) (PreH9 : (j >= right)) (PreH10 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)) (PreH16 : (left <= i)) (PreH17 : (i <= j)) (PreH18 : (j <= right)) (PreH19 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH20 : (Permutation edge_order edge_order1)) (PreH21 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH22 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH23 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH24 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)
|--
  “ (((@Zlength Int) (l_w1)) = n) ”

noncomputable def partitionByWeight_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (pivot_w : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= right)) (PreH2 : (pivot_w = (Znth right l_w (0 : Int)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left <= right)) (PreH7 : (right < n)) (PreH8 : (left <= i)) (PreH9 : (i <= j)) (PreH10 : (j <= right)) (PreH11 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH12 : (Permutation edge_order edge_order1)) (PreH13 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH14 : forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w))) (PreH15 : forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int))))) (PreH16 : ((Znth right l_w1 (0 : Int)) = pivot_w)) ,
  (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < n) ” &&
  “ (((@Zlength Int) (l_u1)) = n) ” &&
  “ (((@Zlength Int) (l_v1)) = n) ” &&
  “ (((@Zlength Int) (l_w1)) = n) ” &&
  “ (j >= right) ” &&
  “ (pivot_w = (Znth right l_w (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (left <= i) ” &&
  “ (i <= j) ” &&
  “ (j <= right) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right) ” &&
  “ forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w)) ” &&
  “ forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int)))) ” &&
  “ ((Znth right l_w1 (0 : Int)) = pivot_w) ”
  &&  (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)

noncomputable def partitionByWeight_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  partitionByWeight_partial_solve_wit_4_pure (programVariables := programVariables) -> partitionByWeight_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def quickByWeightRange_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (retval : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation edge_order edge_order1)) (PreH7 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH8 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval)) (PreH9 : (left < right)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((0 : Int) <= left)) (PreH13 : ((-1) <= right)) (PreH14 : (right < n)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)
  ** ((( &( "pivot" ) )) # Int |-> (retval))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((retval - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval - 1)) ”

noncomputable def quickByWeightRange_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (retval : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation edge_order edge_order1)) (PreH7 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH8 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval)) (PreH9 : (left < right)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((0 : Int) <= left)) (PreH13 : ((-1) <= right)) (PreH14 : (right < n)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)
  ** ((( &( "pivot" ) )) # Int |-> (retval))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quickByWeightRange_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (retval : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (l_u1_2 : (List Int)) (l_v1_2 : (List Int)) (l_w1_2 : (List Int)) (edge_order1_2 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2)) (PreH4 : (Permutation edge_order1 edge_order1_2)) (PreH5 : (same_outside_edge_arrays_range l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left (retval - 1))) (PreH6 : (edge_arrays_range_sorted_by_weight l_w1_2 left (retval - 1))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH12 : (Permutation edge_order edge_order1)) (PreH13 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH14 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval)) (PreH15 : (left < right)) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= INT_MAX)) (PreH18 : ((0 : Int) <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  (intArray.full u n l_u1_2)
  ** (intArray.full v n l_v1_2)
  ** (intArray.full w n l_w1_2)
  ** ((( &( "pivot" ) )) # Int |-> (retval))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((retval + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + 1)) ”

noncomputable def quickByWeightRange_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (retval : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (l_u1_2 : (List Int)) (l_v1_2 : (List Int)) (l_w1_2 : (List Int)) (edge_order1_2 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2)) (PreH4 : (Permutation edge_order1 edge_order1_2)) (PreH5 : (same_outside_edge_arrays_range l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left (retval - 1))) (PreH6 : (edge_arrays_range_sorted_by_weight l_w1_2 left (retval - 1))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH12 : (Permutation edge_order edge_order1)) (PreH13 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH14 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval)) (PreH15 : (left < right)) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= INT_MAX)) (PreH18 : ((0 : Int) <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  (intArray.full u n l_u1_2)
  ** (intArray.full v n l_v1_2)
  ** (intArray.full w n l_w1_2)
  ** ((( &( "pivot" ) )) # Int |-> (retval))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quickByWeightRange_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (retval : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (l_u1_2 : (List Int)) (l_v1_2 : (List Int)) (l_w1_2 : (List Int)) (edge_order1_2 : (List Int)) (l_u1_3 : (List Int)) (l_v1_3 : (List Int)) (l_w1_3 : (List Int)) (edge_order1_3 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_3 l_v1_3 l_w1_3 edge_order1_3)) (PreH4 : (Permutation edge_order1_2 edge_order1_3)) (PreH5 : (same_outside_edge_arrays_range l_u1_2 l_v1_2 l_w1_2 edge_order1_2 l_u1_3 l_v1_3 l_w1_3 edge_order1_3 (retval + 1) right)) (PreH6 : (edge_arrays_range_sorted_by_weight l_w1_3 (retval + 1) right)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2)) (PreH10 : (Permutation edge_order1 edge_order1_2)) (PreH11 : (same_outside_edge_arrays_range l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left (retval - 1))) (PreH12 : (edge_arrays_range_sorted_by_weight l_w1_2 left (retval - 1))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= INT_MAX)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH18 : (Permutation edge_order edge_order1)) (PreH19 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH20 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval)) (PreH21 : (left < right)) (PreH22 : ((0 : Int) <= n)) (PreH23 : (n <= INT_MAX)) (PreH24 : ((0 : Int) <= left)) (PreH25 : ((-1) <= right)) (PreH26 : (right < n)) (PreH27 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  (intArray.full u n l_u1_3)
  ** (intArray.full v n l_v1_3)
  ** (intArray.full w n l_w1_3)
|--
  EX l_u1_4 : (List Int), EX l_v1_4 : (List Int), EX l_w1_4 : (List Int), EX edge_order1_4 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_4 l_v1_4 l_w1_4 edge_order1_4) ” &&
  “ (Permutation edge_order edge_order1_4) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1_4 l_v1_4 l_w1_4 edge_order1_4 left right) ” &&
  “ (edge_arrays_range_sorted_by_weight l_w1_4 left right) ”
  &&  (intArray.full u n l_u1_4)
  ** (intArray.full v n l_v1_4)
  ** (intArray.full w n l_w1_4)
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (l_u1_2 : (List Int)) (l_v1_2 : (List Int)) (l_w1_2 : (List Int)) (edge_order1_2 : (List Int)) (l_u1_3 : (List Int)) (l_v1_3 : (List Int)) (l_w1_3 : (List Int)) (edge_order1_3 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_3 l_v1_3 l_w1_3 edge_order1_3)) (PreH4 : (Permutation edge_order1_2 edge_order1_3)) (PreH5 : (same_outside_edge_arrays_range l_u1_2 l_v1_2 l_w1_2 edge_order1_2 l_u1_3 l_v1_3 l_w1_3 edge_order1_3 (retval + 1) right)) (PreH6 : (edge_arrays_range_sorted_by_weight l_w1_3 (retval + 1) right)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2)) (PreH10 : (Permutation edge_order1 edge_order1_2)) (PreH11 : (same_outside_edge_arrays_range l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left (retval - 1))) (PreH12 : (edge_arrays_range_sorted_by_weight l_w1_2 left (retval - 1))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= INT_MAX)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH18 : (Permutation edge_order edge_order1)) (PreH19 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH20 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval)) (PreH21 : (left < right)) (PreH22 : ((0 : Int) <= n)) (PreH23 : (n <= INT_MAX)) (PreH24 : ((0 : Int) <= left)) (PreH25 : ((-1) <= right)) (PreH26 : (right < n)) (PreH27 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  TT && emp 
|--
  EX edge_order1_4 : (List Int),
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_3 l_v1_3 l_w1_3 edge_order1_4) ” &&
  “ (Permutation edge_order edge_order1_4) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1_3 l_v1_3 l_w1_3 edge_order1_4 left right) ” &&
  “ (edge_arrays_range_sorted_by_weight l_w1_3 left right) ”
  &&  emp
)

noncomputable def quickByWeightRange_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  EX l_u1 : (List Int), EX l_v1 : (List Int), EX l_w1 : (List Int), EX edge_order1 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right) ” &&
  “ (edge_arrays_range_sorted_by_weight l_w1 left right) ”
  &&  (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  TT && emp 
|--
  EX edge_order1 : (List Int),
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u l_v l_w edge_order1 left right) ” &&
  “ (edge_arrays_range_sorted_by_weight l_w left right) ”
  &&  emp
)

noncomputable def quickByWeightRange_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (left < right) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order) ”
  &&  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)

noncomputable def quickByWeightRange_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (retval : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation edge_order edge_order1)) (PreH7 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH8 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval)) (PreH9 : (left < right)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((0 : Int) <= left)) (PreH13 : ((-1) <= right)) (PreH14 : (right < n)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= (retval - 1)) ” &&
  “ ((retval - 1) < n) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right) ” &&
  “ (edge_arrays_partitioned_by_weight_at l_w1 left right retval) ” &&
  “ (left < right) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order) ”
  &&  (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)

noncomputable def quickByWeightRange_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (u : Int) (v : Int) (w : Int) (left : Int) (right : Int) (retval : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (l_u1_2 : (List Int)) (l_v1_2 : (List Int)) (l_w1_2 : (List Int)) (edge_order1_2 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2)) (PreH4 : (Permutation edge_order1 edge_order1_2)) (PreH5 : (same_outside_edge_arrays_range l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left (retval - 1))) (PreH6 : (edge_arrays_range_sorted_by_weight l_w1_2 left (retval - 1))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH12 : (Permutation edge_order edge_order1)) (PreH13 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right)) (PreH14 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval)) (PreH15 : (left < right)) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= INT_MAX)) (PreH18 : ((0 : Int) <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  (intArray.full u n l_u1_2)
  ** (intArray.full v n l_v1_2)
  ** (intArray.full w n l_w1_2)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= (retval + 1)) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2) ” &&
  “ (Permutation edge_order1 edge_order1_2) ” &&
  “ (same_outside_edge_arrays_range l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left (retval - 1)) ” &&
  “ (edge_arrays_range_sorted_by_weight l_w1_2 left (retval - 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right) ” &&
  “ (edge_arrays_partitioned_by_weight_at l_w1 left right retval) ” &&
  “ (left < right) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order) ”
  &&  (intArray.full u n l_u1_2)
  ** (intArray.full v n l_v1_2)
  ** (intArray.full w n l_w1_2)

noncomputable def quickByWeight_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def quickByWeight_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (n : Int) ,
forall (PreH1 : (n > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def quickByWeight_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (n : Int) ,
forall (PreH1 : (n > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def quickByWeight_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (n : Int) ,
forall (PreH1 : (n > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quickByWeight_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (n : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH4 : (Permutation edge_order edge_order1)) (PreH5 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 (0 : Int) (n - 1))) (PreH6 : (edge_arrays_range_sorted_by_weight l_w1 (0 : Int) (n - 1))) (PreH7 : (n > (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)
|--
  EX l_u1_2 : (List Int), EX l_v1_2 : (List Int), EX l_w1_2 : (List Int), EX edge_order1_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (after_sorted_edge_of_input n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2) ” &&
  “ (Permutation edge_order edge_order1_2) ”
  &&  (intArray.full u n l_u1_2)
  ** (intArray.full v n l_v1_2)
  ** (intArray.full w n l_w1_2)
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH4 : (Permutation edge_order edge_order1)) (PreH5 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 (0 : Int) (n - 1))) (PreH6 : (edge_arrays_range_sorted_by_weight l_w1 (0 : Int) (n - 1))) (PreH7 : (n > (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  TT && emp 
|--
  EX edge_order1_2 : (List Int),
  “ (after_sorted_edge_of_input n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1_2) ” &&
  “ (Permutation edge_order edge_order1_2) ”
  &&  emp
)

noncomputable def quickByWeight_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (n : Int) ,
forall (PreH1 : (n <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  EX l_u1 : (List Int), EX l_v1 : (List Int), EX l_w1 : (List Int), EX edge_order1 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (after_sorted_edge_of_input n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ”
  &&  (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1)
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (n : Int) ,
forall (PreH1 : (n <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  TT && emp 
|--
  EX edge_order1 : (List Int),
  “ (after_sorted_edge_of_input n orig_u orig_v orig_w l_u l_v l_w edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ”
  &&  emp
)

noncomputable def quickByWeight_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (edge_order : (List Int)) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (u : Int) (v : Int) (w : Int) (n : Int) ,
forall (PreH1 : (n > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order)) ,
  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((-1) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (n > (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order) ”
  &&  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)

noncomputable def kruskal_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (retval : Int) (repr_of : (Int -> Int)) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (uf_initial n repr_of)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation (Zrange ((0 : Int)) (m)) edge_order1)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  ((( &( "out_u" ) )) # Ptr |->_)
  ** (UF retval n repr_of)
  ** ((( &( "uf" ) )) # Ptr |-> (retval))
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def kruskal_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (retval : Int) (repr_of : (Int -> Int)) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (uf_initial n repr_of)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation (Zrange ((0 : Int)) (m)) edge_order1)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  ((( &( "out_u" ) )) # Ptr |->_)
  ** (UF retval n repr_of)
  ** ((( &( "uf" ) )) # Ptr |-> (retval))
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kruskal_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (retval : Int) (repr_of : (Int -> Int)) (retval_2 : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (uf_initial n repr_of)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation (Zrange ((0 : Int)) (m)) edge_order1)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  ((( &( "out_v" ) )) # Ptr |->_)
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval_2))
  ** (UF retval n repr_of)
  ** ((( &( "uf" ) )) # Ptr |-> (retval))
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def kruskal_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (retval : Int) (repr_of : (Int -> Int)) (retval_2 : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (uf_initial n repr_of)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation (Zrange ((0 : Int)) (m)) edge_order1)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  ((( &( "out_v" ) )) # Ptr |->_)
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval_2))
  ** (UF retval n repr_of)
  ** ((( &( "uf" ) )) # Ptr |-> (retval))
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kruskal_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (retval : Int) (repr_of : (Int -> Int)) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (uf_initial n repr_of)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation (Zrange ((0 : Int)) (m)) edge_order1)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  ((( &( "out_w" ) )) # Ptr |->_)
  ** (intArray.undef_full retval_3 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval_2))
  ** (UF retval n repr_of)
  ** ((( &( "uf" ) )) # Ptr |-> (retval))
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def kruskal_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (retval : Int) (repr_of : (Int -> Int)) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (uf_initial n repr_of)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation (Zrange ((0 : Int)) (m)) edge_order1)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  ((( &( "out_w" ) )) # Ptr |->_)
  ** (intArray.undef_full retval_3 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval_2))
  ** (UF retval n repr_of)
  ** ((( &( "uf" ) )) # Ptr |-> (retval))
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kruskal_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (retval : Int) (repr_of : (Int -> Int)) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (uf_initial n repr_of)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation (Zrange ((0 : Int)) (m)) edge_order1)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  ((( &( "chosen" ) )) # Int |->_)
  ** (intArray.undef_full retval_4 (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (retval_4))
  ** (intArray.undef_full retval_3 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval_2))
  ** (UF retval n repr_of)
  ** ((( &( "uf" ) )) # Ptr |-> (retval))
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def kruskal_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (retval : Int) (repr_of : (Int -> Int)) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (uf_initial n repr_of)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation (Zrange ((0 : Int)) (m)) edge_order1)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "chosen" ) )) # Int |-> ((0 : Int)))
  ** (intArray.undef_full retval_4 (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (retval_4))
  ** (intArray.undef_full retval_3 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval_2))
  ** (UF retval n repr_of)
  ** ((( &( "uf" ) )) # Ptr |-> (retval))
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def kruskal_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= chosen)) (PreH5 : (chosen <= (n - 1))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (m < INT_MAX)) (PreH10 : (array_graph n m orig_u orig_v orig_w g)) (PreH11 : (KruskalEnv g)) (PreH12 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH13 : (kruskal_scan_state g edge_order i chosen s)) (PreH14 : (kruskal_scan_phase g s chosen)) (PreH15 : (union_find_connectivity_matches_state g s repr_of)) (PreH16 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def kruskal_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= chosen)) (PreH5 : (chosen <= (n - 1))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (m < INT_MAX)) (PreH10 : (array_graph n m orig_u orig_v orig_w g)) (PreH11 : (KruskalEnv g)) (PreH12 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH13 : (kruskal_scan_state g edge_order i chosen s)) (PreH14 : (kruskal_scan_phase g s chosen)) (PreH15 : (union_find_connectivity_matches_state g s repr_of)) (PreH16 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kruskal_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (root_u : Int) (root_v : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (root_u ≠ root_v)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < m)) (PreH4 : ((0 : Int) <= chosen)) (PreH5 : (chosen <= (n - 1))) (PreH6 : (chosen < (n - 1))) (PreH7 : (edge_u = (Znth i l_u (0 : Int)))) (PreH8 : (edge_v = (Znth i l_v (0 : Int)))) (PreH9 : (edge_w = (Znth i l_w (0 : Int)))) (PreH10 : ((0 : Int) <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : ((0 : Int) <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : ((0 : Int) <= root_u)) (PreH15 : (root_u < n)) (PreH16 : ((0 : Int) <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g)) (PreH25 : (KruskalEnv g)) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH27 : (kruskal_scan_state g edge_order i chosen s)) (PreH28 : (kruskal_scan_phase g s chosen)) (PreH29 : (union_find_connectivity_matches_state g s repr_of)) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH31 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (intArray.seg out_w (0 : Int) (chosen + 1) (l_out_w ++ (edge_w :: (@List.nil Int))))
  ** (intArray.undef_seg out_w (chosen + 1) (n - 1))
  ** (intArray.seg out_v (0 : Int) (chosen + 1) (l_out_v ++ (edge_v :: (@List.nil Int))))
  ** (intArray.undef_seg out_v (chosen + 1) (n - 1))
  ** (intArray.seg out_u (0 : Int) (chosen + 1) (l_out_u ++ (edge_u :: (@List.nil Int))))
  ** (intArray.undef_seg out_u (chosen + 1) (n - 1))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "edge_u" ) )) # Int |-> (edge_u))
  ** ((( &( "edge_v" ) )) # Int |-> (edge_v))
  ** ((( &( "edge_w" ) )) # Int |-> (edge_w))
  ** ((( &( "root_u" ) )) # Int |-> (root_u))
  ** ((( &( "root_v" ) )) # Int |-> (root_v))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
|--
  “ ((chosen + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (chosen + 1)) ”

noncomputable def kruskal_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (root_u : Int) (root_v : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (root_u ≠ root_v)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < m)) (PreH4 : ((0 : Int) <= chosen)) (PreH5 : (chosen <= (n - 1))) (PreH6 : (chosen < (n - 1))) (PreH7 : (edge_u = (Znth i l_u (0 : Int)))) (PreH8 : (edge_v = (Znth i l_v (0 : Int)))) (PreH9 : (edge_w = (Znth i l_w (0 : Int)))) (PreH10 : ((0 : Int) <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : ((0 : Int) <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : ((0 : Int) <= root_u)) (PreH15 : (root_u < n)) (PreH16 : ((0 : Int) <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g)) (PreH25 : (KruskalEnv g)) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH27 : (kruskal_scan_state g edge_order i chosen s)) (PreH28 : (kruskal_scan_phase g s chosen)) (PreH29 : (union_find_connectivity_matches_state g s repr_of)) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH31 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (intArray.seg out_w (0 : Int) (chosen + 1) (l_out_w ++ (edge_w :: (@List.nil Int))))
  ** (intArray.undef_seg out_w (chosen + 1) (n - 1))
  ** (intArray.seg out_v (0 : Int) (chosen + 1) (l_out_v ++ (edge_v :: (@List.nil Int))))
  ** (intArray.undef_seg out_v (chosen + 1) (n - 1))
  ** (intArray.seg out_u (0 : Int) (chosen + 1) (l_out_u ++ (edge_u :: (@List.nil Int))))
  ** (intArray.undef_seg out_u (chosen + 1) (n - 1))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "edge_u" ) )) # Int |-> (edge_u))
  ** ((( &( "edge_v" ) )) # Int |-> (edge_v))
  ** ((( &( "edge_w" ) )) # Int |-> (edge_w))
  ** ((( &( "root_u" ) )) # Int |-> (root_u))
  ** ((( &( "root_v" ) )) # Int |-> (root_v))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kruskal_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s_after : St) (repr_of_after : (Int -> Int)) (i : Int) (chosen : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (root_u : Int) (root_v : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < m)) (PreH3 : ((0 : Int) <= chosen)) (PreH4 : (chosen <= (n - 1))) (PreH5 : (edge_u = (Znth i l_u (0 : Int)))) (PreH6 : (edge_v = (Znth i l_v (0 : Int)))) (PreH7 : (edge_w = (Znth i l_w (0 : Int)))) (PreH8 : ((0 : Int) <= edge_u)) (PreH9 : (edge_u < n)) (PreH10 : ((0 : Int) <= edge_v)) (PreH11 : (edge_v < n)) (PreH12 : ((0 : Int) <= root_u)) (PreH13 : (root_u < n)) (PreH14 : ((0 : Int) <= root_v)) (PreH15 : (root_v < n)) (PreH16 : (2 <= n)) (PreH17 : (n < INT_MAX)) (PreH18 : (1 <= m)) (PreH19 : (m < INT_MAX)) (PreH20 : (array_graph n m orig_u orig_v orig_w g)) (PreH21 : (KruskalEnv g)) (PreH22 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH23 : (kruskal_scan_state g edge_order (i + 1) chosen s_after)) (PreH24 : (kruskal_scan_phase g s_after chosen)) (PreH25 : (union_find_connectivity_matches_state g s_after repr_of_after)) (PreH26 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s_after)) (PreH27 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of_after)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def kruskal_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s_after : St) (repr_of_after : (Int -> Int)) (i : Int) (chosen : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (root_u : Int) (root_v : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < m)) (PreH3 : ((0 : Int) <= chosen)) (PreH4 : (chosen <= (n - 1))) (PreH5 : (edge_u = (Znth i l_u (0 : Int)))) (PreH6 : (edge_v = (Znth i l_v (0 : Int)))) (PreH7 : (edge_w = (Znth i l_w (0 : Int)))) (PreH8 : ((0 : Int) <= edge_u)) (PreH9 : (edge_u < n)) (PreH10 : ((0 : Int) <= edge_v)) (PreH11 : (edge_v < n)) (PreH12 : ((0 : Int) <= root_u)) (PreH13 : (root_u < n)) (PreH14 : ((0 : Int) <= root_v)) (PreH15 : (root_v < n)) (PreH16 : (2 <= n)) (PreH17 : (n < INT_MAX)) (PreH18 : (1 <= m)) (PreH19 : (m < INT_MAX)) (PreH20 : (array_graph n m orig_u orig_v orig_w g)) (PreH21 : (KruskalEnv g)) (PreH22 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH23 : (kruskal_scan_state g edge_order (i + 1) chosen s_after)) (PreH24 : (kruskal_scan_phase g s_after chosen)) (PreH25 : (union_find_connectivity_matches_state g s_after repr_of_after)) (PreH26 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s_after)) (PreH27 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of_after)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kruskal_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (retval : Int) (repr_of : (Int -> Int)) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (uf_initial n repr_of)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation (Zrange ((0 : Int)) (m)) edge_order1)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "chosen" ) )) # Int |-> ((0 : Int)))
  ** (intArray.undef_full retval_4 (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (retval_4))
  ** (intArray.undef_full retval_3 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval_2))
  ** (UF retval n repr_of)
  ** ((( &( "uf" ) )) # Ptr |-> (retval))
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  EX l_u : (List Int), EX l_v : (List Int), EX l_w : (List Int), EX edge_order : (List Int), EX l_out_u : (List Int), EX l_out_v : (List Int), EX l_out_w : (List Int), EX s : St, EX repr_of_2 : (Int -> Int), EX i : Int, EX chosen : Int, EX uf : Int, EX out_u : Int, EX out_v : Int, EX out_w : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of_2) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of_2)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (retval : Int) (repr_of : (Int -> Int)) ,
forall (PreH1 : (((@Zlength Int) (l_w1)) = m)) (PreH2 : (((@Zlength Int) (l_v1)) = m)) (PreH3 : (((@Zlength Int) (l_u1)) = m)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (uf_initial n repr_of)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= INT_MAX)) (PreH8 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH9 : (Permutation (Zrange ((0 : Int)) (m)) edge_order1)) (PreH10 : (2 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (1 <= m)) (PreH13 : (m < INT_MAX)) (PreH14 : (array_graph n m orig_u orig_v orig_w g)) (PreH15 : (KruskalEnv g)) (PreH16 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  TT && emp 
|--
  EX edge_order : (List Int), EX s : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ (after_sorted_edge_of_input ((@Zlength Int) (l_w1)) orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order) ” &&
  “ (kruskal_scan_state g edge_order (0 : Int) (0 : Int) s) ” &&
  “ (kruskal_scan_phase g s (0 : Int)) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g (0 : Int) (@List.nil Int) (@List.nil Int) (@List.nil Int) s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  emp
)

noncomputable def kruskal_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < n)) (PreH3 : (retval_2 = (repr_of ((Znth i l_v (0 : Int)))))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval < n)) (PreH6 : (retval = (repr_of ((Znth i l_u (0 : Int)))))) (PreH7 : (chosen < (n - 1))) (PreH8 : (i < m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : ((0 : Int) <= chosen)) (PreH12 : (chosen <= (n - 1))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (1 <= m)) (PreH16 : (m < INT_MAX)) (PreH17 : (array_graph n m orig_u orig_v orig_w g)) (PreH18 : (KruskalEnv g)) (PreH19 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH20 : (kruskal_scan_state g edge_order i chosen s)) (PreH21 : (kruskal_scan_phase g s chosen)) (PreH22 : (union_find_connectivity_matches_state g s repr_of)) (PreH23 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH24 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (UF uf n repr_of)
  ** (intArray.full w m l_w)
  ** (intArray.full v m l_v)
  ** (intArray.full u m l_u)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_w_2 : (List Int), EX s_2 : St, EX repr_of_2 : (Int -> Int),
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (chosen < (n - 1)) ” &&
  “ ((Znth i l_u (0 : Int)) = (Znth i l_u_2 (0 : Int))) ” &&
  “ ((Znth i l_v (0 : Int)) = (Znth i l_v_2 (0 : Int))) ” &&
  “ ((Znth i l_w (0 : Int)) = (Znth i l_w_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth i l_u (0 : Int))) ” &&
  “ ((Znth i l_u (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth i l_v (0 : Int))) ” &&
  “ ((Znth i l_v (0 : Int)) < n) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < n) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < n) ” &&
  “ (retval = (repr_of_2 ((Znth i l_u (0 : Int))))) ” &&
  “ (retval_2 = (repr_of_2 ((Znth i l_v (0 : Int))))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 i chosen s_2) ” &&
  “ (kruskal_scan_phase g s_2 chosen) ” &&
  “ (union_find_connectivity_matches_state g s_2 repr_of_2) ” &&
  “ (output_prefix_matches_state g chosen l_out_u_2 l_out_v_2 l_out_w_2 s_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_2)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of_2)
  ** (intArray.full u m l_u_2)
  ** (intArray.full v m l_v_2)
  ** (intArray.full w m l_w_2)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u_2)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v_2)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w_2)
  ** (intArray.undef_seg out_w chosen (n - 1))
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < n)) (PreH3 : (retval_2 = (repr_of ((Znth i l_v (0 : Int)))))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval < n)) (PreH6 : (retval = (repr_of ((Znth i l_u (0 : Int)))))) (PreH7 : (chosen < (n - 1))) (PreH8 : (i < m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : ((0 : Int) <= chosen)) (PreH12 : (chosen <= (n - 1))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (1 <= m)) (PreH16 : (m < INT_MAX)) (PreH17 : (array_graph n m orig_u orig_v orig_w g)) (PreH18 : (KruskalEnv g)) (PreH19 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH20 : (kruskal_scan_state g edge_order i chosen s)) (PreH21 : (kruskal_scan_phase g s chosen)) (PreH22 : (union_find_connectivity_matches_state g s repr_of)) (PreH23 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH24 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  TT && emp 
|--
  EX edge_order_2 : (List Int), EX s_2 : St,
  “ ((0 : Int) <= (Znth i l_u (0 : Int))) ” &&
  “ ((Znth i l_u (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth i l_v (0 : Int))) ” &&
  “ ((Znth i l_v (0 : Int)) < n) ” &&
  “ ((repr_of ((Znth i l_u (0 : Int)))) = (repr_of ((Znth i l_u (0 : Int))))) ” &&
  “ ((repr_of ((Znth i l_v (0 : Int)))) = (repr_of ((Znth i l_v (0 : Int))))) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 i chosen s_2) ” &&
  “ (kruskal_scan_phase g s_2 chosen) ” &&
  “ (union_find_connectivity_matches_state g s_2 repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_2)) (KruskalProg (g)) X) ”
  &&  emp
)

noncomputable def kruskal_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (root_u : Int) (root_v : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) (repr_of1 : (Int -> Int)) ,
forall (PreH1 : (uf_merge n repr_of edge_u edge_v repr_of1)) (PreH2 : (root_u ≠ root_v)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < m)) (PreH5 : ((0 : Int) <= chosen)) (PreH6 : (chosen <= (n - 1))) (PreH7 : (chosen < (n - 1))) (PreH8 : (edge_u = (Znth i l_u (0 : Int)))) (PreH9 : (edge_v = (Znth i l_v (0 : Int)))) (PreH10 : (edge_w = (Znth i l_w (0 : Int)))) (PreH11 : ((0 : Int) <= edge_u)) (PreH12 : (edge_u < n)) (PreH13 : ((0 : Int) <= edge_v)) (PreH14 : (edge_v < n)) (PreH15 : ((0 : Int) <= root_u)) (PreH16 : (root_u < n)) (PreH17 : ((0 : Int) <= root_v)) (PreH18 : (root_v < n)) (PreH19 : (root_u = (repr_of (edge_u)))) (PreH20 : (root_v = (repr_of (edge_v)))) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : (1 <= m)) (PreH24 : (m < INT_MAX)) (PreH25 : (array_graph n m orig_u orig_v orig_w g)) (PreH26 : (KruskalEnv g)) (PreH27 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH28 : (kruskal_scan_state g edge_order i chosen s)) (PreH29 : (kruskal_scan_phase g s chosen)) (PreH30 : (union_find_connectivity_matches_state g s repr_of)) (PreH31 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH32 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (UF uf n repr_of1)
  ** (intArray.seg out_w (0 : Int) (chosen + 1) (l_out_w ++ (edge_w :: (@List.nil Int))))
  ** (intArray.undef_seg out_w (chosen + 1) (n - 1))
  ** (intArray.seg out_v (0 : Int) (chosen + 1) (l_out_v ++ (edge_v :: (@List.nil Int))))
  ** (intArray.undef_seg out_v (chosen + 1) (n - 1))
  ** (intArray.seg out_u (0 : Int) (chosen + 1) (l_out_u ++ (edge_u :: (@List.nil Int))))
  ** (intArray.undef_seg out_u (chosen + 1) (n - 1))
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_w_2 : (List Int), EX l_out_u1 : (List Int), EX l_out_v1 : (List Int), EX l_out_w1 : (List Int), EX s_2 : St, EX s_next : St, EX repr_of_2 : (Int -> Int), EX repr_of1_2 : (Int -> Int), EX e : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ (1 <= (chosen + 1)) ” &&
  “ ((chosen + 1) <= (n - 1)) ” &&
  “ (root_u ≠ root_v) ” &&
  “ (edge_u = (Znth i l_u_2 (0 : Int))) ” &&
  “ (edge_v = (Znth i l_v_2 (0 : Int))) ” &&
  “ (edge_w = (Znth i l_w_2 (0 : Int))) ” &&
  “ ((0 : Int) <= edge_u) ” &&
  “ (edge_u < n) ” &&
  “ ((0 : Int) <= edge_v) ” &&
  “ (edge_v < n) ” &&
  “ ((0 : Int) <= root_u) ” &&
  “ (root_u < n) ” &&
  “ ((0 : Int) <= root_v) ” &&
  “ (root_v < n) ” &&
  “ (root_u = (repr_of_2 (edge_u))) ” &&
  “ (root_v = (repr_of_2 (edge_v))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 i ((chosen + 1) - 1) s_2) ” &&
  “ (kruskal_scan_phase g s_2 ((chosen + 1) - 1)) ” &&
  “ (union_find_connectivity_matches_state g s_2 repr_of_2) ” &&
  “ (output_prefix_matches_state g ((chosen + 1) - 1) l_out_u_2 l_out_v_2 l_out_w_2 s_2) ” &&
  “ (uf_different_class repr_of_2 edge_u edge_v) ” &&
  “ (selected_edge_is_min_edge g edge_order_2 i s_2 e) ” &&
  “ (selected_edge_pair g e edge_u edge_v) ” &&
  “ (selected_edge_add_to_mst s_2 s_next edge_u edge_v e) ” &&
  “ (uf_merge n repr_of_2 edge_u edge_v repr_of1_2) ” &&
  “ (kruskal_scan_state g edge_order_2 (i + 1) (chosen + 1) s_next) ” &&
  “ (kruskal_scan_phase g s_next (chosen + 1)) ” &&
  “ (union_find_connectivity_matches_state g s_next repr_of1_2) ” &&
  “ (output_prefix_matches_state g (chosen + 1) l_out_u1 l_out_v1 l_out_w1 s_next) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_next)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of1_2)
  ** (intArray.full u m l_u_2)
  ** (intArray.full v m l_v_2)
  ** (intArray.full w m l_w_2)
  ** (intArray.seg out_u (0 : Int) (chosen + 1) l_out_u1)
  ** (intArray.undef_seg out_u (chosen + 1) (n - 1))
  ** (intArray.seg out_v (0 : Int) (chosen + 1) l_out_v1)
  ** (intArray.undef_seg out_v (chosen + 1) (n - 1))
  ** (intArray.seg out_w (0 : Int) (chosen + 1) l_out_w1)
  ** (intArray.undef_seg out_w (chosen + 1) (n - 1))
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (root_u : Int) (root_v : Int) (repr_of1 : (Int -> Int)) ,
forall (PreH1 : (uf_merge n repr_of edge_u edge_v repr_of1)) (PreH2 : (root_u ≠ root_v)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < m)) (PreH5 : ((0 : Int) <= chosen)) (PreH6 : (chosen <= (n - 1))) (PreH7 : (chosen < (n - 1))) (PreH8 : (edge_u = (Znth i l_u (0 : Int)))) (PreH9 : (edge_v = (Znth i l_v (0 : Int)))) (PreH10 : (edge_w = (Znth i l_w (0 : Int)))) (PreH11 : ((0 : Int) <= edge_u)) (PreH12 : (edge_u < n)) (PreH13 : ((0 : Int) <= edge_v)) (PreH14 : (edge_v < n)) (PreH15 : ((0 : Int) <= root_u)) (PreH16 : (root_u < n)) (PreH17 : ((0 : Int) <= root_v)) (PreH18 : (root_v < n)) (PreH19 : (root_u = (repr_of (edge_u)))) (PreH20 : (root_v = (repr_of (edge_v)))) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : (1 <= m)) (PreH24 : (m < INT_MAX)) (PreH25 : (array_graph n m orig_u orig_v orig_w g)) (PreH26 : (KruskalEnv g)) (PreH27 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH28 : (kruskal_scan_state g edge_order i chosen s)) (PreH29 : (kruskal_scan_phase g s chosen)) (PreH30 : (union_find_connectivity_matches_state g s repr_of)) (PreH31 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH32 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  TT && emp 
|--
  EX edge_order_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_w_2 : (List Int), EX s_2 : St, EX s_next : St, EX repr_of_2 : (Int -> Int), EX e : Int,
  “ (1 <= (chosen + 1)) ” &&
  “ ((chosen + 1) <= (n - 1)) ” &&
  “ ((repr_of (edge_u)) = (repr_of_2 ((Znth i l_u (0 : Int))))) ” &&
  “ ((repr_of (edge_v)) = (repr_of_2 ((Znth i l_v (0 : Int))))) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 i ((chosen + 1) - 1) s_2) ” &&
  “ (kruskal_scan_phase g s_2 ((chosen + 1) - 1)) ” &&
  “ (union_find_connectivity_matches_state g s_2 repr_of_2) ” &&
  “ (output_prefix_matches_state g ((chosen + 1) - 1) l_out_u_2 l_out_v_2 l_out_w_2 s_2) ” &&
  “ (uf_different_class repr_of_2 (Znth i l_u (0 : Int)) (Znth i l_v (0 : Int))) ” &&
  “ (selected_edge_is_min_edge g edge_order_2 i s_2 e) ” &&
  “ (selected_edge_pair g e (Znth i l_u (0 : Int)) (Znth i l_v (0 : Int))) ” &&
  “ (selected_edge_add_to_mst s_2 s_next (Znth i l_u (0 : Int)) (Znth i l_v (0 : Int)) e) ” &&
  “ (uf_merge n repr_of_2 (Znth i l_u (0 : Int)) (Znth i l_v (0 : Int)) repr_of1) ” &&
  “ (kruskal_scan_state g edge_order_2 (i + 1) (chosen + 1) s_next) ” &&
  “ (kruskal_scan_phase g s_next (chosen + 1)) ” &&
  “ (union_find_connectivity_matches_state g s_next repr_of1) ” &&
  “ (output_prefix_matches_state g (chosen + 1) (l_out_u ++ ((Znth i l_u (0 : Int)) :: (@List.nil Int))) (l_out_v ++ ((Znth i l_v (0 : Int)) :: (@List.nil Int))) (l_out_w ++ ((Znth i l_w (0 : Int)) :: (@List.nil Int))) s_next) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_next)) (KruskalProg (g)) X) ”
  &&  emp
)

noncomputable def kruskal_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (root_u : Int) (root_v : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (root_u = root_v)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < m)) (PreH4 : ((0 : Int) <= chosen)) (PreH5 : (chosen <= (n - 1))) (PreH6 : (chosen < (n - 1))) (PreH7 : (edge_u = (Znth i l_u (0 : Int)))) (PreH8 : (edge_v = (Znth i l_v (0 : Int)))) (PreH9 : (edge_w = (Znth i l_w (0 : Int)))) (PreH10 : ((0 : Int) <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : ((0 : Int) <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : ((0 : Int) <= root_u)) (PreH15 : (root_u < n)) (PreH16 : ((0 : Int) <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g)) (PreH25 : (KruskalEnv g)) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH27 : (kruskal_scan_state g edge_order i chosen s)) (PreH28 : (kruskal_scan_phase g s chosen)) (PreH29 : (union_find_connectivity_matches_state g s repr_of)) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH31 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_w_2 : (List Int), EX s_2 : St, EX repr_of_2 : (Int -> Int),
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (root_u = root_v) ” &&
  “ (edge_u = (Znth i l_u_2 (0 : Int))) ” &&
  “ (edge_v = (Znth i l_v_2 (0 : Int))) ” &&
  “ (edge_w = (Znth i l_w_2 (0 : Int))) ” &&
  “ ((0 : Int) <= edge_u) ” &&
  “ (edge_u < n) ” &&
  “ ((0 : Int) <= edge_v) ” &&
  “ (edge_v < n) ” &&
  “ ((0 : Int) <= root_u) ” &&
  “ (root_u < n) ” &&
  “ ((0 : Int) <= root_v) ” &&
  “ (root_v < n) ” &&
  “ (root_u = (repr_of_2 (edge_u))) ” &&
  “ (root_v = (repr_of_2 (edge_v))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 i chosen s_2) ” &&
  “ (kruskal_scan_phase g s_2 chosen) ” &&
  “ (union_find_connectivity_matches_state g s_2 repr_of_2) ” &&
  “ (output_prefix_matches_state g chosen l_out_u_2 l_out_v_2 l_out_w_2 s_2) ” &&
  “ (uf_same_class repr_of_2 edge_u edge_v) ” &&
  “ (kruskal_scan_state g edge_order_2 (i + 1) chosen s_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_2)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of_2)
  ** (intArray.full u m l_u_2)
  ** (intArray.full v m l_v_2)
  ** (intArray.full w m l_w_2)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u_2)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v_2)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w_2)
  ** (intArray.undef_seg out_w chosen (n - 1))
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (root_u : Int) (root_v : Int) ,
forall (PreH1 : (root_u = root_v)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < m)) (PreH4 : ((0 : Int) <= chosen)) (PreH5 : (chosen <= (n - 1))) (PreH6 : (chosen < (n - 1))) (PreH7 : (edge_u = (Znth i l_u (0 : Int)))) (PreH8 : (edge_v = (Znth i l_v (0 : Int)))) (PreH9 : (edge_w = (Znth i l_w (0 : Int)))) (PreH10 : ((0 : Int) <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : ((0 : Int) <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : ((0 : Int) <= root_u)) (PreH15 : (root_u < n)) (PreH16 : ((0 : Int) <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g)) (PreH25 : (KruskalEnv g)) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH27 : (kruskal_scan_state g edge_order i chosen s)) (PreH28 : (kruskal_scan_phase g s chosen)) (PreH29 : (union_find_connectivity_matches_state g s repr_of)) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH31 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  TT && emp 
|--
  EX edge_order_2 : (List Int), EX s_2 : St,
  “ ((repr_of (edge_v)) = (repr_of ((Znth i l_u (0 : Int))))) ” &&
  “ ((repr_of (edge_v)) = (repr_of ((Znth i l_v (0 : Int))))) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 i chosen s_2) ” &&
  “ (kruskal_scan_phase g s_2 chosen) ” &&
  “ (union_find_connectivity_matches_state g s_2 repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s_2) ” &&
  “ (uf_same_class repr_of (Znth i l_u (0 : Int)) (Znth i l_v (0 : Int))) ” &&
  “ (kruskal_scan_state g edge_order_2 (i + 1) chosen s_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_2)) (KruskalProg (g)) X) ”
  &&  emp
)

noncomputable def kruskal_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (l_out_u1 : (List Int)) (l_out_v1 : (List Int)) (l_out_w1 : (List Int)) (s : St) (s_next : St) (repr_of : (Int -> Int)) (repr_of1 : (Int -> Int)) (e : Int) (i : Int) (chosen : Int) (root_u : Int) (root_v : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < m)) (PreH3 : (1 <= chosen)) (PreH4 : (chosen <= (n - 1))) (PreH5 : (root_u ≠ root_v)) (PreH6 : (edge_u = (Znth i l_u (0 : Int)))) (PreH7 : (edge_v = (Znth i l_v (0 : Int)))) (PreH8 : (edge_w = (Znth i l_w (0 : Int)))) (PreH9 : ((0 : Int) <= edge_u)) (PreH10 : (edge_u < n)) (PreH11 : ((0 : Int) <= edge_v)) (PreH12 : (edge_v < n)) (PreH13 : ((0 : Int) <= root_u)) (PreH14 : (root_u < n)) (PreH15 : ((0 : Int) <= root_v)) (PreH16 : (root_v < n)) (PreH17 : (root_u = (repr_of (edge_u)))) (PreH18 : (root_v = (repr_of (edge_v)))) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (1 <= m)) (PreH22 : (m < INT_MAX)) (PreH23 : (array_graph n m orig_u orig_v orig_w g)) (PreH24 : (KruskalEnv g)) (PreH25 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH26 : (kruskal_scan_state g edge_order i (chosen - 1) s)) (PreH27 : (kruskal_scan_phase g s (chosen - 1))) (PreH28 : (union_find_connectivity_matches_state g s repr_of)) (PreH29 : (output_prefix_matches_state g (chosen - 1) l_out_u l_out_v l_out_w s)) (PreH30 : (uf_different_class repr_of edge_u edge_v)) (PreH31 : (selected_edge_is_min_edge g edge_order i s e)) (PreH32 : (selected_edge_pair g e edge_u edge_v)) (PreH33 : (selected_edge_add_to_mst s s_next edge_u edge_v e)) (PreH34 : (uf_merge n repr_of edge_u edge_v repr_of1)) (PreH35 : (kruskal_scan_state g edge_order (i + 1) chosen s_next)) (PreH36 : (kruskal_scan_phase g s_next chosen)) (PreH37 : (union_find_connectivity_matches_state g s_next repr_of1)) (PreH38 : (output_prefix_matches_state g chosen l_out_u1 l_out_v1 l_out_w1 s_next)) (PreH39 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_next)) (KruskalProg (g)) X)) ,
  (UF uf n repr_of1)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u1)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v1)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w1)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_w_2 : (List Int), EX s_after : St, EX repr_of_after : (Int -> Int),
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (edge_u = (Znth i l_u_2 (0 : Int))) ” &&
  “ (edge_v = (Znth i l_v_2 (0 : Int))) ” &&
  “ (edge_w = (Znth i l_w_2 (0 : Int))) ” &&
  “ ((0 : Int) <= edge_u) ” &&
  “ (edge_u < n) ” &&
  “ ((0 : Int) <= edge_v) ” &&
  “ (edge_v < n) ” &&
  “ ((0 : Int) <= root_u) ” &&
  “ (root_u < n) ” &&
  “ ((0 : Int) <= root_v) ” &&
  “ (root_v < n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 (i + 1) chosen s_after) ” &&
  “ (kruskal_scan_phase g s_after chosen) ” &&
  “ (union_find_connectivity_matches_state g s_after repr_of_after) ” &&
  “ (output_prefix_matches_state g chosen l_out_u_2 l_out_v_2 l_out_w_2 s_after) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of_after)
  ** (intArray.full u m l_u_2)
  ** (intArray.full v m l_v_2)
  ** (intArray.full w m l_w_2)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u_2)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v_2)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w_2)
  ** (intArray.undef_seg out_w chosen (n - 1))
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (l_out_u1 : (List Int)) (l_out_v1 : (List Int)) (l_out_w1 : (List Int)) (s : St) (s_next : St) (repr_of : (Int -> Int)) (repr_of1 : (Int -> Int)) (e : Int) (i : Int) (chosen : Int) (root_u : Int) (root_v : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < m)) (PreH3 : (1 <= chosen)) (PreH4 : (chosen <= (n - 1))) (PreH5 : (root_u ≠ root_v)) (PreH6 : (edge_u = (Znth i l_u (0 : Int)))) (PreH7 : (edge_v = (Znth i l_v (0 : Int)))) (PreH8 : (edge_w = (Znth i l_w (0 : Int)))) (PreH9 : ((0 : Int) <= edge_u)) (PreH10 : (edge_u < n)) (PreH11 : ((0 : Int) <= edge_v)) (PreH12 : (edge_v < n)) (PreH13 : ((0 : Int) <= root_u)) (PreH14 : (root_u < n)) (PreH15 : ((0 : Int) <= root_v)) (PreH16 : (root_v < n)) (PreH17 : (root_u = (repr_of (edge_u)))) (PreH18 : (root_v = (repr_of (edge_v)))) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (1 <= m)) (PreH22 : (m < INT_MAX)) (PreH23 : (array_graph n m orig_u orig_v orig_w g)) (PreH24 : (KruskalEnv g)) (PreH25 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH26 : (kruskal_scan_state g edge_order i (chosen - 1) s)) (PreH27 : (kruskal_scan_phase g s (chosen - 1))) (PreH28 : (union_find_connectivity_matches_state g s repr_of)) (PreH29 : (output_prefix_matches_state g (chosen - 1) l_out_u l_out_v l_out_w s)) (PreH30 : (uf_different_class repr_of edge_u edge_v)) (PreH31 : (selected_edge_is_min_edge g edge_order i s e)) (PreH32 : (selected_edge_pair g e edge_u edge_v)) (PreH33 : (selected_edge_add_to_mst s s_next edge_u edge_v e)) (PreH34 : (uf_merge n repr_of edge_u edge_v repr_of1)) (PreH35 : (kruskal_scan_state g edge_order (i + 1) chosen s_next)) (PreH36 : (kruskal_scan_phase g s_next chosen)) (PreH37 : (union_find_connectivity_matches_state g s_next repr_of1)) (PreH38 : (output_prefix_matches_state g chosen l_out_u1 l_out_v1 l_out_w1 s_next)) (PreH39 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_next)) (KruskalProg (g)) X)) ,
  TT && emp 
|--
  EX edge_order_2 : (List Int), EX s_after : St,
  “ ((0 : Int) <= chosen) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 (i + 1) chosen s_after) ” &&
  “ (kruskal_scan_phase g s_after chosen) ” &&
  “ (union_find_connectivity_matches_state g s_after repr_of1) ” &&
  “ (output_prefix_matches_state g chosen l_out_u1 l_out_v1 l_out_w1 s_after) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X) ”
  &&  emp
)

noncomputable def kruskal_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (root_u : Int) (root_v : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < m)) (PreH3 : ((0 : Int) <= chosen)) (PreH4 : (chosen <= (n - 1))) (PreH5 : (root_u = root_v)) (PreH6 : (edge_u = (Znth i l_u (0 : Int)))) (PreH7 : (edge_v = (Znth i l_v (0 : Int)))) (PreH8 : (edge_w = (Znth i l_w (0 : Int)))) (PreH9 : ((0 : Int) <= edge_u)) (PreH10 : (edge_u < n)) (PreH11 : ((0 : Int) <= edge_v)) (PreH12 : (edge_v < n)) (PreH13 : ((0 : Int) <= root_u)) (PreH14 : (root_u < n)) (PreH15 : ((0 : Int) <= root_v)) (PreH16 : (root_v < n)) (PreH17 : (root_u = (repr_of (edge_u)))) (PreH18 : (root_v = (repr_of (edge_v)))) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (1 <= m)) (PreH22 : (m < INT_MAX)) (PreH23 : (array_graph n m orig_u orig_v orig_w g)) (PreH24 : (KruskalEnv g)) (PreH25 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH26 : (kruskal_scan_state g edge_order i chosen s)) (PreH27 : (kruskal_scan_phase g s chosen)) (PreH28 : (union_find_connectivity_matches_state g s repr_of)) (PreH29 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH30 : (uf_same_class repr_of edge_u edge_v)) (PreH31 : (kruskal_scan_state g edge_order (i + 1) chosen s)) (PreH32 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_w_2 : (List Int), EX s_after : St, EX repr_of_after : (Int -> Int),
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (edge_u = (Znth i l_u_2 (0 : Int))) ” &&
  “ (edge_v = (Znth i l_v_2 (0 : Int))) ” &&
  “ (edge_w = (Znth i l_w_2 (0 : Int))) ” &&
  “ ((0 : Int) <= edge_u) ” &&
  “ (edge_u < n) ” &&
  “ ((0 : Int) <= edge_v) ” &&
  “ (edge_v < n) ” &&
  “ ((0 : Int) <= root_u) ” &&
  “ (root_u < n) ” &&
  “ ((0 : Int) <= root_v) ” &&
  “ (root_v < n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 (i + 1) chosen s_after) ” &&
  “ (kruskal_scan_phase g s_after chosen) ” &&
  “ (union_find_connectivity_matches_state g s_after repr_of_after) ” &&
  “ (output_prefix_matches_state g chosen l_out_u_2 l_out_v_2 l_out_w_2 s_after) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of_after)
  ** (intArray.full u m l_u_2)
  ** (intArray.full v m l_v_2)
  ** (intArray.full w m l_w_2)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u_2)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v_2)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w_2)
  ** (intArray.undef_seg out_w chosen (n - 1))
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (root_u : Int) (root_v : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < m)) (PreH3 : ((0 : Int) <= chosen)) (PreH4 : (chosen <= (n - 1))) (PreH5 : (root_u = root_v)) (PreH6 : (edge_u = (Znth i l_u (0 : Int)))) (PreH7 : (edge_v = (Znth i l_v (0 : Int)))) (PreH8 : (edge_w = (Znth i l_w (0 : Int)))) (PreH9 : ((0 : Int) <= edge_u)) (PreH10 : (edge_u < n)) (PreH11 : ((0 : Int) <= edge_v)) (PreH12 : (edge_v < n)) (PreH13 : ((0 : Int) <= root_u)) (PreH14 : (root_u < n)) (PreH15 : ((0 : Int) <= root_v)) (PreH16 : (root_v < n)) (PreH17 : (root_u = (repr_of (edge_u)))) (PreH18 : (root_v = (repr_of (edge_v)))) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (1 <= m)) (PreH22 : (m < INT_MAX)) (PreH23 : (array_graph n m orig_u orig_v orig_w g)) (PreH24 : (KruskalEnv g)) (PreH25 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH26 : (kruskal_scan_state g edge_order i chosen s)) (PreH27 : (kruskal_scan_phase g s chosen)) (PreH28 : (union_find_connectivity_matches_state g s repr_of)) (PreH29 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH30 : (uf_same_class repr_of edge_u edge_v)) (PreH31 : (kruskal_scan_state g edge_order (i + 1) chosen s)) (PreH32 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  TT && emp 
|--
  EX edge_order_2 : (List Int), EX s_after : St,
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 (i + 1) chosen s_after) ” &&
  “ (kruskal_scan_phase g s_after chosen) ” &&
  “ (union_find_connectivity_matches_state g s_after repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s_after) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X) ”
  &&  emp
)

noncomputable def kruskal_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s_after : St) (repr_of_after : (Int -> Int)) (i : Int) (chosen : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (root_u : Int) (root_v : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < m)) (PreH3 : ((0 : Int) <= chosen)) (PreH4 : (chosen <= (n - 1))) (PreH5 : (edge_u = (Znth i l_u (0 : Int)))) (PreH6 : (edge_v = (Znth i l_v (0 : Int)))) (PreH7 : (edge_w = (Znth i l_w (0 : Int)))) (PreH8 : ((0 : Int) <= edge_u)) (PreH9 : (edge_u < n)) (PreH10 : ((0 : Int) <= edge_v)) (PreH11 : (edge_v < n)) (PreH12 : ((0 : Int) <= root_u)) (PreH13 : (root_u < n)) (PreH14 : ((0 : Int) <= root_v)) (PreH15 : (root_v < n)) (PreH16 : (2 <= n)) (PreH17 : (n < INT_MAX)) (PreH18 : (1 <= m)) (PreH19 : (m < INT_MAX)) (PreH20 : (array_graph n m orig_u orig_v orig_w g)) (PreH21 : (KruskalEnv g)) (PreH22 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH23 : (kruskal_scan_state g edge_order (i + 1) chosen s_after)) (PreH24 : (kruskal_scan_phase g s_after chosen)) (PreH25 : (union_find_connectivity_matches_state g s_after repr_of_after)) (PreH26 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s_after)) (PreH27 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X)) ,
  ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of_after)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_w_2 : (List Int), EX s : St, EX repr_of : (Int -> Int), EX i_2 : Int, EX chosen_2 : Int, EX uf_2 : Int, EX out_u_2 : Int, EX out_v_2 : Int, EX out_w_2 : Int,
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= m) ” &&
  “ ((0 : Int) <= chosen_2) ” &&
  “ (chosen_2 <= (n - 1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 i_2 chosen_2 s) ” &&
  “ (kruskal_scan_phase g s chosen_2) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen_2 l_out_u_2 l_out_v_2 l_out_w_2 s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf_2))
  ** (UF uf_2 n repr_of)
  ** (intArray.full u m l_u_2)
  ** (intArray.full v m l_v_2)
  ** (intArray.full w m l_w_2)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u_2))
  ** (intArray.seg out_u_2 (0 : Int) chosen_2 l_out_u_2)
  ** (intArray.undef_seg out_u_2 chosen_2 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v_2))
  ** (intArray.seg out_v_2 (0 : Int) chosen_2 l_out_v_2)
  ** (intArray.undef_seg out_v_2 chosen_2 (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w_2))
  ** (intArray.seg out_w_2 (0 : Int) chosen_2 l_out_w_2)
  ** (intArray.undef_seg out_w_2 chosen_2 (n - 1))
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s_after : St) (repr_of_after : (Int -> Int)) (i : Int) (chosen : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (root_u : Int) (root_v : Int) ,
forall (PreH1 : (((@Zlength Int) (l_out_w)) = (chosen - (0 : Int)))) (PreH2 : (((@Zlength Int) (l_out_v)) = (chosen - (0 : Int)))) (PreH3 : (((@Zlength Int) (l_out_u)) = (chosen - (0 : Int)))) (PreH4 : (((@Zlength Int) (l_w)) = m)) (PreH5 : (((@Zlength Int) (l_v)) = m)) (PreH6 : (((@Zlength Int) (l_u)) = m)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < m)) (PreH9 : ((0 : Int) <= chosen)) (PreH10 : (chosen <= (n - 1))) (PreH11 : (edge_u = (Znth i l_u (0 : Int)))) (PreH12 : (edge_v = (Znth i l_v (0 : Int)))) (PreH13 : (edge_w = (Znth i l_w (0 : Int)))) (PreH14 : ((0 : Int) <= edge_u)) (PreH15 : (edge_u < n)) (PreH16 : ((0 : Int) <= edge_v)) (PreH17 : (edge_v < n)) (PreH18 : ((0 : Int) <= root_u)) (PreH19 : (root_u < n)) (PreH20 : ((0 : Int) <= root_v)) (PreH21 : (root_v < n)) (PreH22 : (2 <= n)) (PreH23 : (n < INT_MAX)) (PreH24 : (1 <= m)) (PreH25 : (m < INT_MAX)) (PreH26 : (array_graph n m orig_u orig_v orig_w g)) (PreH27 : (KruskalEnv g)) (PreH28 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH29 : (kruskal_scan_state g edge_order (i + 1) chosen s_after)) (PreH30 : (kruskal_scan_phase g s_after chosen)) (PreH31 : (union_find_connectivity_matches_state g s_after repr_of_after)) (PreH32 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s_after)) (PreH33 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X)) ,
  TT && emp 
|--
  EX edge_order_2 : (List Int), EX s : St,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (l_w))) ” &&
  “ (after_sorted_edge_of_input ((@Zlength Int) (l_w)) orig_u orig_v orig_w l_u l_v l_w edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 (i + 1) chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of_after) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  emp
)

noncomputable def kruskal_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (out_u : Int) (out_v : Int) (out_w : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i >= m)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= m)) (PreH5 : ((0 : Int) <= chosen)) (PreH6 : (chosen <= (n - 1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH14 : (kruskal_scan_state g edge_order i chosen s)) (PreH15 : (kruskal_scan_phase g s chosen)) (PreH16 : (union_find_connectivity_matches_state g s repr_of)) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  ((&(((retval) # struct "mst_tree") ->ₛ "ru")) # Ptr |-> (out_u))
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rv")) # Ptr |-> (out_v))
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rw")) # Ptr |-> (out_w))
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX lru : (List Int), EX lrv : (List Int), EX lrw : (List Int), EX rg : G, EX retval_ru : Int, EX retval_rv : Int, EX retval_rw : Int,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_result_graph_matches_array lru lrv lrw g rg) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full u m l_u_2)
  ** (intArray.full v m l_v_2)
  ** (intArray.full w m l_w_2)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "ru")) # Ptr |-> (retval_ru))
  ** (intArray.full retval_ru (n - 1) lru)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rv")) # Ptr |-> (retval_rv))
  ** (intArray.full retval_rv (n - 1) lrv)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rw")) # Ptr |-> (retval_rw))
  ** (intArray.full retval_rw (n - 1) lrw)
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (out_u : Int) (out_v : Int) (out_w : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i >= m)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= m)) (PreH5 : ((0 : Int) <= chosen)) (PreH6 : (chosen <= (n - 1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH14 : (kruskal_scan_state g edge_order i chosen s)) (PreH15 : (kruskal_scan_phase g s chosen)) (PreH16 : (union_find_connectivity_matches_state g s repr_of)) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  EX edge_order_2 : (List Int), EX lru : (List Int), EX lrv : (List Int), EX lrw : (List Int), EX rg : G,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order_2) ” &&
  “ (kruskal_result_graph_matches_array lru lrv lrw g rg) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full out_u (n - 1) lru)
  ** (intArray.full out_v (n - 1) lrv)
  ** (intArray.full out_w (n - 1) lrw)
)

noncomputable def kruskal_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (out_u : Int) (out_v : Int) (out_w : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (chosen >= (n - 1))) (PreH3 : (i < m)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= m)) (PreH6 : ((0 : Int) <= chosen)) (PreH7 : (chosen <= (n - 1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (m < INT_MAX)) (PreH12 : (array_graph n m orig_u orig_v orig_w g)) (PreH13 : (KruskalEnv g)) (PreH14 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH15 : (kruskal_scan_state g edge_order i chosen s)) (PreH16 : (kruskal_scan_phase g s chosen)) (PreH17 : (union_find_connectivity_matches_state g s repr_of)) (PreH18 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  ((&(((retval) # struct "mst_tree") ->ₛ "ru")) # Ptr |-> (out_u))
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rv")) # Ptr |-> (out_v))
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rw")) # Ptr |-> (out_w))
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX lru : (List Int), EX lrv : (List Int), EX lrw : (List Int), EX rg : G, EX retval_ru : Int, EX retval_rv : Int, EX retval_rw : Int,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_result_graph_matches_array lru lrv lrw g rg) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full u m l_u_2)
  ** (intArray.full v m l_v_2)
  ** (intArray.full w m l_w_2)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "ru")) # Ptr |-> (retval_ru))
  ** (intArray.full retval_ru (n - 1) lru)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rv")) # Ptr |-> (retval_rv))
  ** (intArray.full retval_rv (n - 1) lrv)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rw")) # Ptr |-> (retval_rw))
  ** (intArray.full retval_rw (n - 1) lrw)
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (chosen >= (n - 1))) (PreH3 : (i < m)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= m)) (PreH6 : ((0 : Int) <= chosen)) (PreH7 : (chosen <= (n - 1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (m < INT_MAX)) (PreH12 : (array_graph n m orig_u orig_v orig_w g)) (PreH13 : (KruskalEnv g)) (PreH14 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH15 : (kruskal_scan_state g edge_order i chosen s)) (PreH16 : (kruskal_scan_phase g s chosen)) (PreH17 : (union_find_connectivity_matches_state g s repr_of)) (PreH18 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  TT && emp 
|--
  EX rg : G,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (kruskal_result_graph_matches_array l_out_u l_out_v l_out_w g rg) ”
  &&  emp
)

noncomputable def kruskal_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (m < INT_MAX)) (PreH5 : (array_graph n m orig_u orig_v orig_w g)) (PreH6 : (KruskalEnv g)) (PreH7 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  (intArray.full u m orig_u)
  ** (intArray.full v m orig_v)
  ** (intArray.full w m orig_w)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= INT_MAX) ” &&
  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X) ”
  &&  (intArray.full u m orig_u)
  ** (intArray.full v m orig_v)
  ** (intArray.full w m orig_w)

noncomputable def kruskal_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= INT_MAX)) (PreH3 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH4 : (Permutation (Zrange ((0 : Int)) (m)) edge_order1)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (m < INT_MAX)) (PreH9 : (array_graph n m orig_u orig_v orig_w g)) (PreH10 : (KruskalEnv g)) (PreH11 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH12 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)
|--
  “ ((0 : Int) < n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= INT_MAX) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation (Zrange ((0 : Int)) (m)) edge_order1) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X) ”
  &&  (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)

noncomputable def kruskal_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (retval : Int) (repr_of : (Int -> Int)) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (uf_initial n repr_of)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation (Zrange ((0 : Int)) (m)) edge_order1)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  (UF retval n repr_of)
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)
|--
  “ ((n - 1) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (uf_initial n repr_of) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= INT_MAX) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation (Zrange ((0 : Int)) (m)) edge_order1) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X) ”
  &&  (UF retval n repr_of)
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)

noncomputable def kruskal_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (retval : Int) (repr_of : (Int -> Int)) (retval_2 : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (uf_initial n repr_of)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation (Zrange ((0 : Int)) (m)) edge_order1)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  (intArray.undef_full retval_2 (n - 1))
  ** (UF retval n repr_of)
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)
|--
  “ ((n - 1) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (uf_initial n repr_of) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= INT_MAX) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation (Zrange ((0 : Int)) (m)) edge_order1) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X) ”
  &&  (intArray.undef_full retval_2 (n - 1))
  ** (UF retval n repr_of)
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)

noncomputable def kruskal_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u1 : (List Int)) (l_v1 : (List Int)) (l_w1 : (List Int)) (edge_order1 : (List Int)) (retval : Int) (repr_of : (Int -> Int)) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (uf_initial n repr_of)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1)) (PreH6 : (Permutation (Zrange ((0 : Int)) (m)) edge_order1)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m)))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X)) ,
  (intArray.undef_full retval_3 (n - 1))
  ** (intArray.undef_full retval_2 (n - 1))
  ** (UF retval n repr_of)
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)
|--
  “ ((n - 1) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (uf_initial n repr_of) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= INT_MAX) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation (Zrange ((0 : Int)) (m)) edge_order1) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X) ”
  &&  (intArray.undef_full retval_3 (n - 1))
  ** (intArray.undef_full retval_2 (n - 1))
  ** (UF retval n repr_of)
  ** (intArray.full u m l_u1)
  ** (intArray.full v m l_v1)
  ** (intArray.full w m l_w1)

noncomputable def kruskal_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (chosen < (n - 1))) (PreH2 : (i < m)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= m)) (PreH5 : ((0 : Int) <= chosen)) (PreH6 : (chosen <= (n - 1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH14 : (kruskal_scan_state g edge_order i chosen s)) (PreH15 : (kruskal_scan_phase g s chosen)) (PreH16 : (union_find_connectivity_matches_state g s repr_of)) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ (chosen < (n - 1)) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  (((u + (i * sizeof(INT)))) # Int |-> ((Znth i l_u (0 : Int))))
  ** (intArray.missing_i u i (0 : Int) m l_u)
  ** (UF uf n repr_of)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))

noncomputable def kruskal_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (chosen < (n - 1))) (PreH2 : (i < m)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= m)) (PreH5 : ((0 : Int) <= chosen)) (PreH6 : (chosen <= (n - 1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH14 : (kruskal_scan_state g edge_order i chosen s)) (PreH15 : (kruskal_scan_phase g s chosen)) (PreH16 : (union_find_connectivity_matches_state g s repr_of)) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (intArray.full u m l_u)
  ** (UF uf n repr_of)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ (chosen < (n - 1)) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  (((v + (i * sizeof(INT)))) # Int |-> ((Znth i l_v (0 : Int))))
  ** (intArray.missing_i v i (0 : Int) m l_v)
  ** (intArray.full u m l_u)
  ** (UF uf n repr_of)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))

noncomputable def kruskal_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (chosen < (n - 1))) (PreH2 : (i < m)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= m)) (PreH5 : ((0 : Int) <= chosen)) (PreH6 : (chosen <= (n - 1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH14 : (kruskal_scan_state g edge_order i chosen s)) (PreH15 : (kruskal_scan_phase g s chosen)) (PreH16 : (union_find_connectivity_matches_state g s repr_of)) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (intArray.full v m l_v)
  ** (intArray.full u m l_u)
  ** (UF uf n repr_of)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ (chosen < (n - 1)) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  (((w + (i * sizeof(INT)))) # Int |-> ((Znth i l_w (0 : Int))))
  ** (intArray.missing_i w i (0 : Int) m l_w)
  ** (intArray.full v m l_v)
  ** (intArray.full u m l_u)
  ** (UF uf n repr_of)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))

noncomputable def kruskal_partial_solve_wit_9_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (chosen < (n - 1))) (PreH2 : (i < m)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= m)) (PreH5 : ((0 : Int) <= chosen)) (PreH6 : (chosen <= (n - 1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH14 : (kruskal_scan_state g edge_order i chosen s)) (PreH15 : (kruskal_scan_phase g s chosen)) (PreH16 : (union_find_connectivity_matches_state g s repr_of)) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  ((( &( "root_u" ) )) # Int |->_)
  ** (intArray.full w m l_w)
  ** ((( &( "edge_w" ) )) # Int |-> ((Znth i l_w (0 : Int))))
  ** (intArray.full v m l_v)
  ** ((( &( "edge_v" ) )) # Int |-> ((Znth i l_v (0 : Int))))
  ** (intArray.full u m l_u)
  ** ((( &( "edge_u" ) )) # Int |-> ((Znth i l_u (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ ((Znth i l_u (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth i l_u (0 : Int))) ”
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : ((Znth i l_u (0 : Int)) <= INT_MAX)) (PreH6 : ((Znth i l_v (0 : Int)) <= INT_MAX)) (PreH7 : ((Znth i l_w (0 : Int)) <= INT_MAX)) (PreH8 : (n >= INT_MIN)) (PreH9 : (chosen >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : ((Znth i l_u (0 : Int)) >= INT_MIN)) (PreH13 : ((Znth i l_v (0 : Int)) >= INT_MIN)) (PreH14 : ((Znth i l_w (0 : Int)) >= INT_MIN)) (PreH15 : (chosen < (n - 1))) (PreH16 : (i < m)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= m)) (PreH19 : ((0 : Int) <= chosen)) (PreH20 : (chosen <= (n - 1))) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : (1 <= m)) (PreH24 : (m < INT_MAX)) (PreH25 : (array_graph n m orig_u orig_v orig_w g)) (PreH26 : (KruskalEnv g)) (PreH27 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH28 : (kruskal_scan_state g edge_order i chosen s)) (PreH29 : (kruskal_scan_phase g s chosen)) (PreH30 : (union_find_connectivity_matches_state g s repr_of)) (PreH31 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH32 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  ((( &( "root_u" ) )) # Int |->_)
  ** (intArray.full w m l_w)
  ** ((( &( "edge_w" ) )) # Int |-> ((Znth i l_w (0 : Int))))
  ** (intArray.full v m l_v)
  ** ((( &( "edge_v" ) )) # Int |-> ((Znth i l_v (0 : Int))))
  ** (intArray.full u m l_u)
  ** ((( &( "edge_u" ) )) # Int |-> ((Znth i l_u (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ ((0 : Int) <= (Znth i l_u (0 : Int))) ” &&
  “ ((Znth i l_u (0 : Int)) < n) ”
)

noncomputable def kruskal_partial_solve_wit_9_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : ((Znth i l_u (0 : Int)) <= INT_MAX)) (PreH6 : ((Znth i l_v (0 : Int)) <= INT_MAX)) (PreH7 : ((Znth i l_w (0 : Int)) <= INT_MAX)) (PreH8 : (n >= INT_MIN)) (PreH9 : (chosen >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : ((Znth i l_u (0 : Int)) >= INT_MIN)) (PreH13 : ((Znth i l_v (0 : Int)) >= INT_MIN)) (PreH14 : ((Znth i l_w (0 : Int)) >= INT_MIN)) (PreH15 : (chosen < (n - 1))) (PreH16 : (i < m)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= m)) (PreH19 : ((0 : Int) <= chosen)) (PreH20 : (chosen <= (n - 1))) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : (1 <= m)) (PreH24 : (m < INT_MAX)) (PreH25 : (array_graph n m orig_u orig_v orig_w g)) (PreH26 : (KruskalEnv g)) (PreH27 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH28 : (kruskal_scan_state g edge_order i chosen s)) (PreH29 : (kruskal_scan_phase g s chosen)) (PreH30 : (union_find_connectivity_matches_state g s repr_of)) (PreH31 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH32 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  ((( &( "root_u" ) )) # Int |->_)
  ** (intArray.full w m l_w)
  ** ((( &( "edge_w" ) )) # Int |-> ((Znth i l_w (0 : Int))))
  ** (intArray.full v m l_v)
  ** ((( &( "edge_v" ) )) # Int |-> ((Znth i l_v (0 : Int))))
  ** (intArray.full u m l_u)
  ** ((( &( "edge_u" ) )) # Int |-> ((Znth i l_u (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ ((0 : Int) <= (Znth i l_u (0 : Int))) ”

noncomputable def kruskal_partial_solve_wit_9_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : ((Znth i l_u (0 : Int)) <= INT_MAX)) (PreH6 : ((Znth i l_v (0 : Int)) <= INT_MAX)) (PreH7 : ((Znth i l_w (0 : Int)) <= INT_MAX)) (PreH8 : (n >= INT_MIN)) (PreH9 : (chosen >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : ((Znth i l_u (0 : Int)) >= INT_MIN)) (PreH13 : ((Znth i l_v (0 : Int)) >= INT_MIN)) (PreH14 : ((Znth i l_w (0 : Int)) >= INT_MIN)) (PreH15 : (chosen < (n - 1))) (PreH16 : (i < m)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= m)) (PreH19 : ((0 : Int) <= chosen)) (PreH20 : (chosen <= (n - 1))) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : (1 <= m)) (PreH24 : (m < INT_MAX)) (PreH25 : (array_graph n m orig_u orig_v orig_w g)) (PreH26 : (KruskalEnv g)) (PreH27 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH28 : (kruskal_scan_state g edge_order i chosen s)) (PreH29 : (kruskal_scan_phase g s chosen)) (PreH30 : (union_find_connectivity_matches_state g s repr_of)) (PreH31 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH32 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  ((( &( "root_u" ) )) # Int |->_)
  ** (intArray.full w m l_w)
  ** ((( &( "edge_w" ) )) # Int |-> ((Znth i l_w (0 : Int))))
  ** (intArray.full v m l_v)
  ** ((( &( "edge_v" ) )) # Int |-> ((Znth i l_v (0 : Int))))
  ** (intArray.full u m l_u)
  ** ((( &( "edge_u" ) )) # Int |-> ((Znth i l_u (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ ((Znth i l_u (0 : Int)) < n) ”

noncomputable def kruskal_partial_solve_wit_9_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (chosen < (n - 1))) (PreH2 : (i < m)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= m)) (PreH5 : ((0 : Int) <= chosen)) (PreH6 : (chosen <= (n - 1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH14 : (kruskal_scan_state g edge_order i chosen s)) (PreH15 : (kruskal_scan_phase g s chosen)) (PreH16 : (union_find_connectivity_matches_state g s repr_of)) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (intArray.full w m l_w)
  ** (intArray.full v m l_v)
  ** (intArray.full u m l_u)
  ** (UF uf n repr_of)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ ((0 : Int) <= (Znth i l_u (0 : Int))) ” &&
  “ ((Znth i l_u (0 : Int)) < n) ” &&
  “ (chosen < (n - 1)) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of)
  ** (intArray.full w m l_w)
  ** (intArray.full v m l_v)
  ** (intArray.full u m l_u)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))

noncomputable def kruskal_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  kruskal_partial_solve_wit_9_pure (programVariables := programVariables) -> kruskal_partial_solve_wit_9_aux (programVariables := programVariables)

noncomputable def kruskal_partial_solve_wit_10_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < n)) (PreH3 : (retval = (repr_of ((Znth i l_u (0 : Int)))))) (PreH4 : (chosen < (n - 1))) (PreH5 : (i < m)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= m)) (PreH8 : ((0 : Int) <= chosen)) (PreH9 : (chosen <= (n - 1))) (PreH10 : (2 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (1 <= m)) (PreH13 : (m < INT_MAX)) (PreH14 : (array_graph n m orig_u orig_v orig_w g)) (PreH15 : (KruskalEnv g)) (PreH16 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH17 : (kruskal_scan_state g edge_order i chosen s)) (PreH18 : (kruskal_scan_phase g s chosen)) (PreH19 : (union_find_connectivity_matches_state g s repr_of)) (PreH20 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  ((( &( "root_v" ) )) # Int |->_)
  ** (UF uf n repr_of)
  ** ((( &( "root_u" ) )) # Int |-> (retval))
  ** (intArray.full w m l_w)
  ** ((( &( "edge_w" ) )) # Int |-> ((Znth i l_w (0 : Int))))
  ** (intArray.full v m l_v)
  ** ((( &( "edge_v" ) )) # Int |-> ((Znth i l_v (0 : Int))))
  ** (intArray.full u m l_u)
  ** ((( &( "edge_u" ) )) # Int |-> ((Znth i l_u (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ ((Znth i l_v (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth i l_v (0 : Int))) ”
) ∨
(
forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) (retval : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : ((Znth i l_u (0 : Int)) <= INT_MAX)) (PreH6 : ((Znth i l_v (0 : Int)) <= INT_MAX)) (PreH7 : ((Znth i l_w (0 : Int)) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (n >= INT_MIN)) (PreH10 : (chosen >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : ((Znth i l_u (0 : Int)) >= INT_MIN)) (PreH14 : ((Znth i l_v (0 : Int)) >= INT_MIN)) (PreH15 : ((Znth i l_w (0 : Int)) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : ((0 : Int) <= retval)) (PreH18 : (retval < n)) (PreH19 : (retval = (repr_of ((Znth i l_u (0 : Int)))))) (PreH20 : (chosen < (n - 1))) (PreH21 : (i < m)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= chosen)) (PreH25 : (chosen <= (n - 1))) (PreH26 : (2 <= n)) (PreH27 : (n < INT_MAX)) (PreH28 : (1 <= m)) (PreH29 : (m < INT_MAX)) (PreH30 : (array_graph n m orig_u orig_v orig_w g)) (PreH31 : (KruskalEnv g)) (PreH32 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH33 : (kruskal_scan_state g edge_order i chosen s)) (PreH34 : (kruskal_scan_phase g s chosen)) (PreH35 : (union_find_connectivity_matches_state g s repr_of)) (PreH36 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH37 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  ((( &( "root_v" ) )) # Int |->_)
  ** (UF uf n repr_of)
  ** ((( &( "root_u" ) )) # Int |-> (retval))
  ** (intArray.full w m l_w)
  ** ((( &( "edge_w" ) )) # Int |-> ((Znth i l_w (0 : Int))))
  ** (intArray.full v m l_v)
  ** ((( &( "edge_v" ) )) # Int |-> ((Znth i l_v (0 : Int))))
  ** (intArray.full u m l_u)
  ** ((( &( "edge_u" ) )) # Int |-> ((Znth i l_u (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ ((0 : Int) <= (Znth i l_v (0 : Int))) ” &&
  “ ((Znth i l_v (0 : Int)) < n) ”
)

noncomputable def kruskal_partial_solve_wit_10_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) (retval : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : ((Znth i l_u (0 : Int)) <= INT_MAX)) (PreH6 : ((Znth i l_v (0 : Int)) <= INT_MAX)) (PreH7 : ((Znth i l_w (0 : Int)) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (n >= INT_MIN)) (PreH10 : (chosen >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : ((Znth i l_u (0 : Int)) >= INT_MIN)) (PreH14 : ((Znth i l_v (0 : Int)) >= INT_MIN)) (PreH15 : ((Znth i l_w (0 : Int)) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : ((0 : Int) <= retval)) (PreH18 : (retval < n)) (PreH19 : (retval = (repr_of ((Znth i l_u (0 : Int)))))) (PreH20 : (chosen < (n - 1))) (PreH21 : (i < m)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= chosen)) (PreH25 : (chosen <= (n - 1))) (PreH26 : (2 <= n)) (PreH27 : (n < INT_MAX)) (PreH28 : (1 <= m)) (PreH29 : (m < INT_MAX)) (PreH30 : (array_graph n m orig_u orig_v orig_w g)) (PreH31 : (KruskalEnv g)) (PreH32 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH33 : (kruskal_scan_state g edge_order i chosen s)) (PreH34 : (kruskal_scan_phase g s chosen)) (PreH35 : (union_find_connectivity_matches_state g s repr_of)) (PreH36 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH37 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  ((( &( "root_v" ) )) # Int |->_)
  ** (UF uf n repr_of)
  ** ((( &( "root_u" ) )) # Int |-> (retval))
  ** (intArray.full w m l_w)
  ** ((( &( "edge_w" ) )) # Int |-> ((Znth i l_w (0 : Int))))
  ** (intArray.full v m l_v)
  ** ((( &( "edge_v" ) )) # Int |-> ((Znth i l_v (0 : Int))))
  ** (intArray.full u m l_u)
  ** ((( &( "edge_u" ) )) # Int |-> ((Znth i l_u (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ ((0 : Int) <= (Znth i l_v (0 : Int))) ”

noncomputable def kruskal_partial_solve_wit_10_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) (retval : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : ((Znth i l_u (0 : Int)) <= INT_MAX)) (PreH6 : ((Znth i l_v (0 : Int)) <= INT_MAX)) (PreH7 : ((Znth i l_w (0 : Int)) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (n >= INT_MIN)) (PreH10 : (chosen >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : ((Znth i l_u (0 : Int)) >= INT_MIN)) (PreH14 : ((Znth i l_v (0 : Int)) >= INT_MIN)) (PreH15 : ((Znth i l_w (0 : Int)) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : ((0 : Int) <= retval)) (PreH18 : (retval < n)) (PreH19 : (retval = (repr_of ((Znth i l_u (0 : Int)))))) (PreH20 : (chosen < (n - 1))) (PreH21 : (i < m)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= chosen)) (PreH25 : (chosen <= (n - 1))) (PreH26 : (2 <= n)) (PreH27 : (n < INT_MAX)) (PreH28 : (1 <= m)) (PreH29 : (m < INT_MAX)) (PreH30 : (array_graph n m orig_u orig_v orig_w g)) (PreH31 : (KruskalEnv g)) (PreH32 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH33 : (kruskal_scan_state g edge_order i chosen s)) (PreH34 : (kruskal_scan_phase g s chosen)) (PreH35 : (union_find_connectivity_matches_state g s repr_of)) (PreH36 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH37 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  ((( &( "root_v" ) )) # Int |->_)
  ** (UF uf n repr_of)
  ** ((( &( "root_u" ) )) # Int |-> (retval))
  ** (intArray.full w m l_w)
  ** ((( &( "edge_w" ) )) # Int |-> ((Znth i l_w (0 : Int))))
  ** (intArray.full v m l_v)
  ** ((( &( "edge_v" ) )) # Int |-> ((Znth i l_v (0 : Int))))
  ** (intArray.full u m l_u)
  ** ((( &( "edge_u" ) )) # Int |-> ((Znth i l_u (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ ((Znth i l_v (0 : Int)) < n) ”

noncomputable def kruskal_partial_solve_wit_10_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < n)) (PreH3 : (retval = (repr_of ((Znth i l_u (0 : Int)))))) (PreH4 : (chosen < (n - 1))) (PreH5 : (i < m)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= m)) (PreH8 : ((0 : Int) <= chosen)) (PreH9 : (chosen <= (n - 1))) (PreH10 : (2 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (1 <= m)) (PreH13 : (m < INT_MAX)) (PreH14 : (array_graph n m orig_u orig_v orig_w g)) (PreH15 : (KruskalEnv g)) (PreH16 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH17 : (kruskal_scan_state g edge_order i chosen s)) (PreH18 : (kruskal_scan_phase g s chosen)) (PreH19 : (union_find_connectivity_matches_state g s repr_of)) (PreH20 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (UF uf n repr_of)
  ** (intArray.full w m l_w)
  ** (intArray.full v m l_v)
  ** (intArray.full u m l_u)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ ((0 : Int) <= (Znth i l_v (0 : Int))) ” &&
  “ ((Znth i l_v (0 : Int)) < n) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < n) ” &&
  “ (retval = (repr_of ((Znth i l_u (0 : Int))))) ” &&
  “ (chosen < (n - 1)) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of)
  ** (intArray.full w m l_w)
  ** (intArray.full v m l_v)
  ** (intArray.full u m l_u)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))

noncomputable def kruskal_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  kruskal_partial_solve_wit_10_pure (programVariables := programVariables) -> kruskal_partial_solve_wit_10_aux (programVariables := programVariables)

noncomputable def kruskal_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (root_u : Int) (root_v : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (root_u ≠ root_v)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < m)) (PreH4 : ((0 : Int) <= chosen)) (PreH5 : (chosen <= (n - 1))) (PreH6 : (chosen < (n - 1))) (PreH7 : (edge_u = (Znth i l_u (0 : Int)))) (PreH8 : (edge_v = (Znth i l_v (0 : Int)))) (PreH9 : (edge_w = (Znth i l_w (0 : Int)))) (PreH10 : ((0 : Int) <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : ((0 : Int) <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : ((0 : Int) <= root_u)) (PreH15 : (root_u < n)) (PreH16 : ((0 : Int) <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g)) (PreH25 : (KruskalEnv g)) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH27 : (kruskal_scan_state g edge_order i chosen s)) (PreH28 : (kruskal_scan_phase g s chosen)) (PreH29 : (union_find_connectivity_matches_state g s repr_of)) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH31 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ (root_u ≠ root_v) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (chosen < (n - 1)) ” &&
  “ (edge_u = (Znth i l_u (0 : Int))) ” &&
  “ (edge_v = (Znth i l_v (0 : Int))) ” &&
  “ (edge_w = (Znth i l_w (0 : Int))) ” &&
  “ ((0 : Int) <= edge_u) ” &&
  “ (edge_u < n) ” &&
  “ ((0 : Int) <= edge_v) ” &&
  “ (edge_v < n) ” &&
  “ ((0 : Int) <= root_u) ” &&
  “ (root_u < n) ” &&
  “ ((0 : Int) <= root_v) ” &&
  “ (root_v < n) ” &&
  “ (root_u = (repr_of (edge_u))) ” &&
  “ (root_v = (repr_of (edge_v))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  (((out_u + (chosen * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out_u (chosen + 1) (n - 1))
  ** (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))

noncomputable def kruskal_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (root_u : Int) (root_v : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (root_u ≠ root_v)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < m)) (PreH4 : ((0 : Int) <= chosen)) (PreH5 : (chosen <= (n - 1))) (PreH6 : (chosen < (n - 1))) (PreH7 : (edge_u = (Znth i l_u (0 : Int)))) (PreH8 : (edge_v = (Znth i l_v (0 : Int)))) (PreH9 : (edge_w = (Znth i l_w (0 : Int)))) (PreH10 : ((0 : Int) <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : ((0 : Int) <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : ((0 : Int) <= root_u)) (PreH15 : (root_u < n)) (PreH16 : ((0 : Int) <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g)) (PreH25 : (KruskalEnv g)) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH27 : (kruskal_scan_state g edge_order i chosen s)) (PreH28 : (kruskal_scan_phase g s chosen)) (PreH29 : (union_find_connectivity_matches_state g s repr_of)) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH31 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (intArray.seg out_u (0 : Int) (chosen + 1) (l_out_u ++ (edge_u :: (@List.nil Int))))
  ** (intArray.undef_seg out_u (chosen + 1) (n - 1))
  ** (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ (root_u ≠ root_v) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (chosen < (n - 1)) ” &&
  “ (edge_u = (Znth i l_u (0 : Int))) ” &&
  “ (edge_v = (Znth i l_v (0 : Int))) ” &&
  “ (edge_w = (Znth i l_w (0 : Int))) ” &&
  “ ((0 : Int) <= edge_u) ” &&
  “ (edge_u < n) ” &&
  “ ((0 : Int) <= edge_v) ” &&
  “ (edge_v < n) ” &&
  “ ((0 : Int) <= root_u) ” &&
  “ (root_u < n) ” &&
  “ ((0 : Int) <= root_v) ” &&
  “ (root_v < n) ” &&
  “ (root_u = (repr_of (edge_u))) ” &&
  “ (root_v = (repr_of (edge_v))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  (((out_v + (chosen * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out_v (chosen + 1) (n - 1))
  ** (intArray.seg out_u (0 : Int) (chosen + 1) (l_out_u ++ (edge_u :: (@List.nil Int))))
  ** (intArray.undef_seg out_u (chosen + 1) (n - 1))
  ** (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))

noncomputable def kruskal_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (root_u : Int) (root_v : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (root_u ≠ root_v)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < m)) (PreH4 : ((0 : Int) <= chosen)) (PreH5 : (chosen <= (n - 1))) (PreH6 : (chosen < (n - 1))) (PreH7 : (edge_u = (Znth i l_u (0 : Int)))) (PreH8 : (edge_v = (Znth i l_v (0 : Int)))) (PreH9 : (edge_w = (Znth i l_w (0 : Int)))) (PreH10 : ((0 : Int) <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : ((0 : Int) <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : ((0 : Int) <= root_u)) (PreH15 : (root_u < n)) (PreH16 : ((0 : Int) <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g)) (PreH25 : (KruskalEnv g)) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH27 : (kruskal_scan_state g edge_order i chosen s)) (PreH28 : (kruskal_scan_phase g s chosen)) (PreH29 : (union_find_connectivity_matches_state g s repr_of)) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH31 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (intArray.seg out_v (0 : Int) (chosen + 1) (l_out_v ++ (edge_v :: (@List.nil Int))))
  ** (intArray.undef_seg out_v (chosen + 1) (n - 1))
  ** (intArray.seg out_u (0 : Int) (chosen + 1) (l_out_u ++ (edge_u :: (@List.nil Int))))
  ** (intArray.undef_seg out_u (chosen + 1) (n - 1))
  ** (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ (root_u ≠ root_v) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (chosen < (n - 1)) ” &&
  “ (edge_u = (Znth i l_u (0 : Int))) ” &&
  “ (edge_v = (Znth i l_v (0 : Int))) ” &&
  “ (edge_w = (Znth i l_w (0 : Int))) ” &&
  “ ((0 : Int) <= edge_u) ” &&
  “ (edge_u < n) ” &&
  “ ((0 : Int) <= edge_v) ” &&
  “ (edge_v < n) ” &&
  “ ((0 : Int) <= root_u) ” &&
  “ (root_u < n) ” &&
  “ ((0 : Int) <= root_v) ” &&
  “ (root_v < n) ” &&
  “ (root_u = (repr_of (edge_u))) ” &&
  “ (root_v = (repr_of (edge_v))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  (((out_w + (chosen * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out_w (chosen + 1) (n - 1))
  ** (intArray.seg out_v (0 : Int) (chosen + 1) (l_out_v ++ (edge_v :: (@List.nil Int))))
  ** (intArray.undef_seg out_v (chosen + 1) (n - 1))
  ** (intArray.seg out_u (0 : Int) (chosen + 1) (l_out_u ++ (edge_u :: (@List.nil Int))))
  ** (intArray.undef_seg out_u (chosen + 1) (n - 1))
  ** (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)

noncomputable def kruskal_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (edge_u : Int) (edge_v : Int) (edge_w : Int) (root_u : Int) (root_v : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (root_u ≠ root_v)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < m)) (PreH4 : ((0 : Int) <= chosen)) (PreH5 : (chosen <= (n - 1))) (PreH6 : (chosen < (n - 1))) (PreH7 : (edge_u = (Znth i l_u (0 : Int)))) (PreH8 : (edge_v = (Znth i l_v (0 : Int)))) (PreH9 : (edge_w = (Znth i l_w (0 : Int)))) (PreH10 : ((0 : Int) <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : ((0 : Int) <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : ((0 : Int) <= root_u)) (PreH15 : (root_u < n)) (PreH16 : ((0 : Int) <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g)) (PreH25 : (KruskalEnv g)) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH27 : (kruskal_scan_state g edge_order i chosen s)) (PreH28 : (kruskal_scan_phase g s chosen)) (PreH29 : (union_find_connectivity_matches_state g s repr_of)) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH31 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (intArray.seg out_w (0 : Int) (chosen + 1) (l_out_w ++ (edge_w :: (@List.nil Int))))
  ** (intArray.undef_seg out_w (chosen + 1) (n - 1))
  ** (intArray.seg out_v (0 : Int) (chosen + 1) (l_out_v ++ (edge_v :: (@List.nil Int))))
  ** (intArray.undef_seg out_v (chosen + 1) (n - 1))
  ** (intArray.seg out_u (0 : Int) (chosen + 1) (l_out_u ++ (edge_u :: (@List.nil Int))))
  ** (intArray.undef_seg out_u (chosen + 1) (n - 1))
  ** (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
|--
  “ ((0 : Int) <= edge_u) ” &&
  “ (edge_u < n) ” &&
  “ ((0 : Int) <= edge_v) ” &&
  “ (edge_v < n) ” &&
  “ (root_u ≠ root_v) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (chosen < (n - 1)) ” &&
  “ (edge_u = (Znth i l_u (0 : Int))) ” &&
  “ (edge_v = (Znth i l_v (0 : Int))) ” &&
  “ (edge_w = (Znth i l_w (0 : Int))) ” &&
  “ ((0 : Int) <= edge_u) ” &&
  “ (edge_u < n) ” &&
  “ ((0 : Int) <= edge_v) ” &&
  “ (edge_v < n) ” &&
  “ ((0 : Int) <= root_u) ” &&
  “ (root_u < n) ” &&
  “ ((0 : Int) <= root_v) ” &&
  “ (root_v < n) ” &&
  “ (root_u = (repr_of (edge_u))) ” &&
  “ (root_v = (repr_of (edge_v))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of)
  ** (intArray.seg out_w (0 : Int) (chosen + 1) (l_out_w ++ (edge_w :: (@List.nil Int))))
  ** (intArray.undef_seg out_w (chosen + 1) (n - 1))
  ** (intArray.seg out_v (0 : Int) (chosen + 1) (l_out_v ++ (edge_v :: (@List.nil Int))))
  ** (intArray.undef_seg out_v (chosen + 1) (n - 1))
  ** (intArray.seg out_u (0 : Int) (chosen + 1) (l_out_u ++ (edge_u :: (@List.nil Int))))
  ** (intArray.undef_seg out_u (chosen + 1) (n - 1))
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)

noncomputable def kruskal_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= chosen)) (PreH5 : (chosen <= (n - 1))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (m < INT_MAX)) (PreH10 : (array_graph n m orig_u orig_v orig_w g)) (PreH11 : (KruskalEnv g)) (PreH12 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH13 : (kruskal_scan_state g edge_order i chosen s)) (PreH14 : (kruskal_scan_phase g s chosen)) (PreH15 : (union_find_connectivity_matches_state g s repr_of)) (PreH16 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ (i >= m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))

noncomputable def kruskal_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (uf : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (chosen >= (n - 1))) (PreH2 : (i < m)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= m)) (PreH5 : ((0 : Int) <= chosen)) (PreH6 : (chosen <= (n - 1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH14 : (kruskal_scan_state g edge_order i chosen s)) (PreH15 : (kruskal_scan_phase g s chosen)) (PreH16 : (union_find_connectivity_matches_state g s repr_of)) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ (chosen >= (n - 1)) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of)
  ** (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)

noncomputable def kruskal_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= chosen)) (PreH5 : (chosen <= (n - 1))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (m < INT_MAX)) (PreH10 : (array_graph n m orig_u orig_v orig_w g)) (PreH11 : (KruskalEnv g)) (PreH12 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH13 : (kruskal_scan_state g edge_order i chosen s)) (PreH14 : (kruskal_scan_phase g s chosen)) (PreH15 : (union_find_connectivity_matches_state g s repr_of)) (PreH16 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))
|--
  “ (i >= m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.undef_seg out_u chosen (n - 1))
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.undef_seg out_v chosen (n - 1))
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
  ** (intArray.undef_seg out_w chosen (n - 1))

noncomputable def kruskal_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (X : (Unit -> (St -> Prop))) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) (l_u : (List Int)) (l_v : (List Int)) (l_w : (List Int)) (edge_order : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_w : (List Int)) (s : St) (repr_of : (Int -> Int)) (i : Int) (chosen : Int) (out_u : Int) (out_v : Int) (out_w : Int) ,
forall (PreH1 : (chosen >= (n - 1))) (PreH2 : (i < m)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= m)) (PreH5 : ((0 : Int) <= chosen)) (PreH6 : (chosen <= (n - 1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g)) (PreH12 : (KruskalEnv g)) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order)) (PreH14 : (kruskal_scan_state g edge_order i chosen s)) (PreH15 : (kruskal_scan_phase g s chosen)) (PreH16 : (union_find_connectivity_matches_state g s repr_of)) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X)) ,
  (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)
|--
  “ (chosen >= (n - 1)) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** (intArray.seg out_u (0 : Int) chosen l_out_u)
  ** (intArray.seg out_v (0 : Int) chosen l_out_v)
  ** (intArray.seg out_w (0 : Int) chosen l_out_w)

noncomputable def kruskal_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (orig_u : (List Int)) (orig_v : (List Int)) (orig_w : (List Int)) (g : G) (u : Int) (v : Int) (w : Int) (n : Int) (m : Int) ,
  (“ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m))) ”
  &&  (intArray.full u m orig_u)
  ** (intArray.full v m orig_v)
  ** (intArray.full w m orig_w))
|--
  EX orig_u_2 : (List Int),
  EX orig_v_2 : (List Int),
  EX orig_w_2 : (List Int),
  EX g_2 : G,
  EX X : (Unit -> (St -> Prop)),
  (“ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u_2 orig_v_2 orig_w_2 g_2) ” &&
  “ (KruskalEnv g_2) ” &&
  “ (edge_arrays_ordered_by m orig_u_2 orig_v_2 orig_w_2 orig_u_2 orig_v_2 orig_w_2 (Zrange ((0 : Int)) (m))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g_2)) (KruskalProg (g_2)) X) ”
  &&  (intArray.full u m orig_u_2)
  ** (intArray.full v m orig_v_2)
  ** (intArray.full w m orig_w_2))
  **
  (ALL retval : Int,
  (EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX lru_2 : (List Int), EX lrv_2 : (List Int), EX lrw_2 : (List Int), EX rg_2 : G, EX retval_ru_2 : Int, EX retval_rv_2 : Int, EX retval_rw_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (after_sorted_edge_of_input m orig_u_2 orig_v_2 orig_w_2 l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_result_graph_matches_array lru_2 lrv_2 lrw_2 g_2 rg_2) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full u m l_u_2)
  ** (intArray.full v m l_v_2)
  ** (intArray.full w m l_w_2)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "ru")) # Ptr |-> (retval_ru_2))
  ** (intArray.full retval_ru_2 (n - 1) lru_2)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rv")) # Ptr |-> (retval_rv_2))
  ** (intArray.full retval_rv_2 (n - 1) lrv_2)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rw")) # Ptr |-> (retval_rw_2))
  ** (intArray.full retval_rw_2 (n - 1) lrw_2))
  -*
  (EX l_u : (List Int), EX l_v : (List Int), EX l_w : (List Int), EX edge_order : (List Int), EX lru : (List Int), EX lrv : (List Int), EX lrw : (List Int), EX rg : G, EX retval_ru : Int, EX retval_rv : Int, EX retval_rw : Int,
  “ (return_is_mst g rg) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_result_graph_matches_array lru lrv lrw g rg) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "ru")) # Ptr |-> (retval_ru))
  ** (intArray.full retval_ru (n - 1) lru)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rv")) # Ptr |-> (retval_rv))
  ** (intArray.full retval_rv (n - 1) lrv)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rw")) # Ptr |-> (retval_rw))
  ** (intArray.full retval_rw (n - 1) lrw)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_swap_int_return_wit_1 : swap_int_return_wit_1 (programVariables := programVariables)
  proof_of_swap_edge_partial_solve_wit_1 : swap_edge_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_swap_edge_partial_solve_wit_2 : swap_edge_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_swap_edge_partial_solve_wit_3 : swap_edge_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_swap_edge_partial_solve_wit_4 : swap_edge_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_swap_edge_partial_solve_wit_5 : swap_edge_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_swap_edge_partial_solve_wit_6 : swap_edge_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_partitionByWeight_safety_wit_1 : partitionByWeight_safety_wit_1 (programVariables := programVariables)
  proof_of_partitionByWeight_safety_wit_2 : partitionByWeight_safety_wit_2 (programVariables := programVariables)
  proof_of_partitionByWeight_safety_wit_3 : partitionByWeight_safety_wit_3 (programVariables := programVariables)
  proof_of_partitionByWeight_safety_wit_4 : partitionByWeight_safety_wit_4 (programVariables := programVariables)
  proof_of_partitionByWeight_safety_wit_5 : partitionByWeight_safety_wit_5 (programVariables := programVariables)
  proof_of_partitionByWeight_safety_wit_6 : partitionByWeight_safety_wit_6 (programVariables := programVariables)
  proof_of_partitionByWeight_partial_solve_wit_1 : partitionByWeight_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_partitionByWeight_partial_solve_wit_2 : partitionByWeight_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_partitionByWeight_partial_solve_wit_3 : partitionByWeight_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_partitionByWeight_partial_solve_wit_4 : partitionByWeight_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_quickByWeightRange_safety_wit_1 : quickByWeightRange_safety_wit_1 (programVariables := programVariables)
  proof_of_quickByWeightRange_safety_wit_2 : quickByWeightRange_safety_wit_2 (programVariables := programVariables)
  proof_of_quickByWeightRange_safety_wit_3 : quickByWeightRange_safety_wit_3 (programVariables := programVariables)
  proof_of_quickByWeightRange_safety_wit_4 : quickByWeightRange_safety_wit_4 (programVariables := programVariables)
  proof_of_quickByWeightRange_partial_solve_wit_1 : quickByWeightRange_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_quickByWeightRange_partial_solve_wit_2 : quickByWeightRange_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_quickByWeightRange_partial_solve_wit_3 : quickByWeightRange_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_quickByWeight_safety_wit_1 : quickByWeight_safety_wit_1 (programVariables := programVariables)
  proof_of_quickByWeight_safety_wit_2 : quickByWeight_safety_wit_2 (programVariables := programVariables)
  proof_of_quickByWeight_safety_wit_3 : quickByWeight_safety_wit_3 (programVariables := programVariables)
  proof_of_quickByWeight_safety_wit_4 : quickByWeight_safety_wit_4 (programVariables := programVariables)
  proof_of_quickByWeight_partial_solve_wit_1 : quickByWeight_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_kruskal_safety_wit_1 : kruskal_safety_wit_1 (programVariables := programVariables)
  proof_of_kruskal_safety_wit_2 : kruskal_safety_wit_2 (programVariables := programVariables)
  proof_of_kruskal_safety_wit_3 : kruskal_safety_wit_3 (programVariables := programVariables)
  proof_of_kruskal_safety_wit_4 : kruskal_safety_wit_4 (programVariables := programVariables)
  proof_of_kruskal_safety_wit_5 : kruskal_safety_wit_5 (programVariables := programVariables)
  proof_of_kruskal_safety_wit_6 : kruskal_safety_wit_6 (programVariables := programVariables)
  proof_of_kruskal_safety_wit_7 : kruskal_safety_wit_7 (programVariables := programVariables)
  proof_of_kruskal_safety_wit_8 : kruskal_safety_wit_8 (programVariables := programVariables)
  proof_of_kruskal_safety_wit_9 : kruskal_safety_wit_9 (programVariables := programVariables)
  proof_of_kruskal_safety_wit_10 : kruskal_safety_wit_10 (programVariables := programVariables)
  proof_of_kruskal_safety_wit_11 : kruskal_safety_wit_11 (programVariables := programVariables)
  proof_of_kruskal_safety_wit_12 : kruskal_safety_wit_12 (programVariables := programVariables)
  proof_of_kruskal_safety_wit_13 : kruskal_safety_wit_13 (programVariables := programVariables)
  proof_of_kruskal_safety_wit_14 : kruskal_safety_wit_14 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_1 : kruskal_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_2 : kruskal_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_3 : kruskal_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_4 : kruskal_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_5 : kruskal_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_6 : kruskal_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_7 : kruskal_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_8 : kruskal_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_9 : kruskal_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_10 : kruskal_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_11 : kruskal_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_12 : kruskal_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_13 : kruskal_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_14 : kruskal_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_15 : kruskal_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_16 : kruskal_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_17 : kruskal_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_18 : kruskal_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_swap_edge_entail_wit_1 : swap_edge_entail_wit_1 (programVariables := programVariables)
  proof_of_swap_edge_entail_wit_2 : swap_edge_entail_wit_2 (programVariables := programVariables)
  proof_of_swap_edge_return_wit_1 : swap_edge_return_wit_1 (programVariables := programVariables)
  proof_of_swap_edge_return_wit_2 : swap_edge_return_wit_2 (programVariables := programVariables)
  proof_of_swap_edge_return_wit_3 : swap_edge_return_wit_3 (programVariables := programVariables)
  proof_of_swap_edge_partial_solve_wit_1_pure : swap_edge_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_swap_edge_partial_solve_wit_2_pure : swap_edge_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_swap_edge_partial_solve_wit_3_pure : swap_edge_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_swap_edge_partial_solve_wit_4_pure : swap_edge_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_swap_edge_partial_solve_wit_5_pure : swap_edge_partial_solve_wit_5_pure (programVariables := programVariables)
  proof_of_swap_edge_partial_solve_wit_6_pure : swap_edge_partial_solve_wit_6_pure (programVariables := programVariables)
  proof_of_partitionByWeight_entail_wit_1 : partitionByWeight_entail_wit_1 (programVariables := programVariables)
  proof_of_partitionByWeight_entail_wit_2_1 : partitionByWeight_entail_wit_2_1 (programVariables := programVariables)
  proof_of_partitionByWeight_entail_wit_2_2 : partitionByWeight_entail_wit_2_2 (programVariables := programVariables)
  proof_of_partitionByWeight_return_wit_1 : partitionByWeight_return_wit_1 (programVariables := programVariables)
  proof_of_partitionByWeight_partial_solve_wit_3_pure : partitionByWeight_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_partitionByWeight_partial_solve_wit_4_pure : partitionByWeight_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_quickByWeightRange_return_wit_1 : quickByWeightRange_return_wit_1 (programVariables := programVariables)
  proof_of_quickByWeightRange_return_wit_2 : quickByWeightRange_return_wit_2 (programVariables := programVariables)
  proof_of_quickByWeight_return_wit_1 : quickByWeight_return_wit_1 (programVariables := programVariables)
  proof_of_quickByWeight_return_wit_2 : quickByWeight_return_wit_2 (programVariables := programVariables)
  proof_of_kruskal_entail_wit_1 : kruskal_entail_wit_1 (programVariables := programVariables)
  proof_of_kruskal_entail_wit_2 : kruskal_entail_wit_2 (programVariables := programVariables)
  proof_of_kruskal_entail_wit_3 : kruskal_entail_wit_3 (programVariables := programVariables)
  proof_of_kruskal_entail_wit_4 : kruskal_entail_wit_4 (programVariables := programVariables)
  proof_of_kruskal_entail_wit_5_1 : kruskal_entail_wit_5_1 (programVariables := programVariables)
  proof_of_kruskal_entail_wit_5_2 : kruskal_entail_wit_5_2 (programVariables := programVariables)
  proof_of_kruskal_entail_wit_6 : kruskal_entail_wit_6 (programVariables := programVariables)
  proof_of_kruskal_return_wit_1 : kruskal_return_wit_1 (programVariables := programVariables)
  proof_of_kruskal_return_wit_2 : kruskal_return_wit_2 (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_9_pure : kruskal_partial_solve_wit_9_pure (programVariables := programVariables)
  proof_of_kruskal_partial_solve_wit_10_pure : kruskal_partial_solve_wit_10_pure (programVariables := programVariables)
  proof_of_kruskal_low_level_spec_entail_high_level_spec : kruskal_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal
