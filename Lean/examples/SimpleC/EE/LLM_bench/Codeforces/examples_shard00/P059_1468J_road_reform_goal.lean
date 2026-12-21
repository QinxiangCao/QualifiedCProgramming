import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P059_1468J_road_reform_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def cmp_edge_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH2 : ((ztriple_3 (left)) > (ztriple_3 (right)))) ,
  ((( &( "b" ) )) # Int64 |-> ((ztriple_3 (right))))
  ** ((( &( "a" ) )) # Int64 |-> ((ztriple_3 (left))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  “ ((1 - (0 : Int)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (1 - (0 : Int))) ”

noncomputable def cmp_edge_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (left)) < (ztriple_3 (right)))) (PreH2 : ((ztriple_3 (left)) <= (ztriple_3 (right)))) ,
  ((( &( "b" ) )) # Int64 |-> ((ztriple_3 (right))))
  ** ((( &( "a" ) )) # Int64 |-> ((ztriple_3 (left))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  “ (((0 : Int) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) - 1)) ”

noncomputable def cmp_edge_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH2 : ((ztriple_3 (left)) <= (ztriple_3 (right)))) ,
  ((( &( "b" ) )) # Int64 |-> ((ztriple_3 (right))))
  ** ((( &( "a" ) )) # Int64 |-> ((ztriple_3 (left))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  “ (((0 : Int) - (0 : Int)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) - (0 : Int))) ”

noncomputable def cmp_edge_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (left)) < (ztriple_3 (right)))) (PreH2 : ((ztriple_3 (left)) > (ztriple_3 (right)))) ,
  ((( &( "b" ) )) # Int64 |-> ((ztriple_3 (right))))
  ** ((( &( "a" ) )) # Int64 |-> ((ztriple_3 (left))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  “ False ”

noncomputable def cmp_edge_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))
|--
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
) ∨
(
forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))
|--
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
)

noncomputable def cmp_edge_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))
|--
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))

noncomputable def cmp_edge_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH2 : ((ztriple_3 (left)) <= (ztriple_3 (right)))) ,
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  “ (RoadCompareResult left right ((0 : Int) - (0 : Int))) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))
) ∨
(
forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (right)) <= 9223372036854775807)) (PreH2 : ((ztriple_3 (left)) <= 9223372036854775807)) (PreH3 : ((ztriple_3 (right)) >= (-9223372036854775808))) (PreH4 : ((ztriple_3 (left)) >= (-9223372036854775808))) (PreH5 : (((ztriple_2 (right)) - 1) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) <= (ztriple_3 (right)))) ,
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  “ (RoadCompareResult left right ((0 : Int) - (0 : Int))) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))
)

noncomputable def cmp_edge_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (right)) <= 9223372036854775807)) (PreH2 : ((ztriple_3 (left)) <= 9223372036854775807)) (PreH3 : ((ztriple_3 (right)) >= (-9223372036854775808))) (PreH4 : ((ztriple_3 (left)) >= (-9223372036854775808))) (PreH5 : (((ztriple_2 (right)) - 1) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) <= (ztriple_3 (right)))) ,
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  “ (RoadCompareResult left right ((0 : Int) - (0 : Int))) ”

noncomputable def cmp_edge_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (right)) <= 9223372036854775807)) (PreH2 : ((ztriple_3 (left)) <= 9223372036854775807)) (PreH3 : ((ztriple_3 (right)) >= (-9223372036854775808))) (PreH4 : ((ztriple_3 (left)) >= (-9223372036854775808))) (PreH5 : (((ztriple_2 (right)) - 1) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) <= (ztriple_3 (right)))) ,
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))

noncomputable def cmp_edge_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (left)) < (ztriple_3 (right)))) (PreH2 : ((ztriple_3 (left)) <= (ztriple_3 (right)))) ,
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  “ (RoadCompareResult left right ((0 : Int) - 1)) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))
) ∨
(
forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (right)) <= 9223372036854775807)) (PreH2 : ((ztriple_3 (left)) <= 9223372036854775807)) (PreH3 : ((ztriple_3 (right)) >= (-9223372036854775808))) (PreH4 : ((ztriple_3 (left)) >= (-9223372036854775808))) (PreH5 : (((ztriple_2 (right)) - 1) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) < (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) <= (ztriple_3 (right)))) ,
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  “ (RoadCompareResult left right ((0 : Int) - 1)) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))
)

noncomputable def cmp_edge_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (right)) <= 9223372036854775807)) (PreH2 : ((ztriple_3 (left)) <= 9223372036854775807)) (PreH3 : ((ztriple_3 (right)) >= (-9223372036854775808))) (PreH4 : ((ztriple_3 (left)) >= (-9223372036854775808))) (PreH5 : (((ztriple_2 (right)) - 1) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) < (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) <= (ztriple_3 (right)))) ,
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  “ (RoadCompareResult left right ((0 : Int) - 1)) ”

noncomputable def cmp_edge_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (right)) <= 9223372036854775807)) (PreH2 : ((ztriple_3 (left)) <= 9223372036854775807)) (PreH3 : ((ztriple_3 (right)) >= (-9223372036854775808))) (PreH4 : ((ztriple_3 (left)) >= (-9223372036854775808))) (PreH5 : (((ztriple_2 (right)) - 1) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) < (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) <= (ztriple_3 (right)))) ,
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))

noncomputable def cmp_edge_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH2 : ((ztriple_3 (left)) > (ztriple_3 (right)))) ,
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  “ (RoadCompareResult left right (1 - (0 : Int))) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))
) ∨
(
forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (right)) <= 9223372036854775807)) (PreH2 : ((ztriple_3 (left)) <= 9223372036854775807)) (PreH3 : ((ztriple_3 (right)) >= (-9223372036854775808))) (PreH4 : ((ztriple_3 (left)) >= (-9223372036854775808))) (PreH5 : (((ztriple_2 (right)) - 1) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) > (ztriple_3 (right)))) ,
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  “ (RoadCompareResult left right (1 - (0 : Int))) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))
)

noncomputable def cmp_edge_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (right)) <= 9223372036854775807)) (PreH2 : ((ztriple_3 (left)) <= 9223372036854775807)) (PreH3 : ((ztriple_3 (right)) >= (-9223372036854775808))) (PreH4 : ((ztriple_3 (left)) >= (-9223372036854775808))) (PreH5 : (((ztriple_2 (right)) - 1) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) > (ztriple_3 (right)))) ,
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  “ (RoadCompareResult left right (1 - (0 : Int))) ”

noncomputable def cmp_edge_return_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : ((Int × Int) × Int)) (right : ((Int × Int) × Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((ztriple_3 (right)) <= 9223372036854775807)) (PreH2 : ((ztriple_3 (left)) <= 9223372036854775807)) (PreH3 : ((ztriple_3 (right)) >= (-9223372036854775808))) (PreH4 : ((ztriple_3 (left)) >= (-9223372036854775808))) (PreH5 : (((ztriple_2 (right)) - 1) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) > (ztriple_3 (right)))) ,
  ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (left)) - 1)))
  ** ((&(((x) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (left))))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 (right)) - 1)))
  ** ((&(((y) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 (right))))
|--
  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))

noncomputable def find_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (p : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x < n)) (PreH3 : (((@Zlength Int) (parents)) = n)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i parents (0 : Int))) ∧ ((Znth i parents (0 : Int)) < n)))) (PreH5 : (DSUState n roads chosen parents)) ,
  (intArray.full p n parents)
|--
  EX current_parents : (List Int),
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ (((@Zlength Int) (current_parents)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n))) ” &&
  “ (DSUState n roads chosen parents) ” &&
  “ (DSURootsPreserved parents current_parents) ” &&
  “ (FindProgress n roads chosen x x current_parents) ”
  &&  (intArray.full p n current_parents)
) ∨
(
forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (x : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x < n)) (PreH3 : (((@Zlength Int) (parents)) = n)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i parents (0 : Int))) ∧ ((Znth i parents (0 : Int)) < n)))) (PreH5 : (DSUState n roads chosen parents)) ,
  TT && emp 
|--
  “ (FindProgress n roads chosen x x parents) ” &&
  “ (DSURootsPreserved parents parents) ”
  &&  emp
)

noncomputable def find_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (x : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x < n)) (PreH3 : (((@Zlength Int) (parents)) = n)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i parents (0 : Int))) ∧ ((Znth i parents (0 : Int)) < n)))) (PreH5 : (DSUState n roads chosen parents)) ,
  (FindProgress n roads chosen x x parents)

noncomputable def find_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (x : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x < n)) (PreH3 : (((@Zlength Int) (parents)) = n)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i parents (0 : Int))) ∧ ((Znth i parents (0 : Int)) < n)))) (PreH5 : (DSUState n roads chosen parents)) ,
  (DSURootsPreserved parents parents)

noncomputable def find_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (p : Int) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) ≠ x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  (intArray.full p n ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)))
|--
  EX current_parents_2 : (List Int),
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= (Znth x_2 ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)) (0 : Int))) ” &&
  “ ((Znth x_2 ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)) (0 : Int)) < n) ” &&
  “ (((@Zlength Int) (current_parents_2)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents_2 (0 : Int))) ∧ ((Znth i current_parents_2 (0 : Int)) < n))) ” &&
  “ (DSUState n roads chosen parents) ” &&
  “ (DSURootsPreserved parents current_parents_2) ” &&
  “ (FindProgress n roads chosen x (Znth x_2 ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)) (0 : Int)) current_parents_2) ”
  &&  (intArray.full p n current_parents_2)
) ∨
(
forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) ≠ x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  TT && emp 
|--
  “ (FindProgress n roads chosen x (Znth x_2 ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)) (0 : Int)) ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents))) ” &&
  “ (DSURootsPreserved parents ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)) (0 : Int))) ∧ ((Znth i ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)) (0 : Int)) < n))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)))) = n) ” &&
  “ ((Znth x_2 ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)) (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth x_2 ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)) (0 : Int))) ”
  &&  emp
)

noncomputable def find_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) ≠ x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  (FindProgress n roads chosen x (Znth x_2 ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)) (0 : Int)) ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)))

noncomputable def find_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) ≠ x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  (DSURootsPreserved parents ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)))

noncomputable def find_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) ≠ x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)) (0 : Int))) ∧ ((Znth i ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)) (0 : Int)) < n)))

noncomputable def find_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) ≠ x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  (((@Zlength Int) (((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)))) = n)

noncomputable def find_entail_wit_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) ≠ x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  ((Znth x_2 ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)) (0 : Int)) < n)

noncomputable def find_entail_wit_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) ≠ x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  ((0 : Int) <= (Znth x_2 ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)) (0 : Int)))

noncomputable def find_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (p : Int) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) = x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  (intArray.full p n current_parents)
|--
  EX parents_after : (List Int),
  “ ((0 : Int) <= x_2) ” &&
  “ (x_2 < n) ” &&
  “ (((@Zlength Int) (parents_after)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i parents_after (0 : Int))) ∧ ((Znth i parents_after (0 : Int)) < n))) ” &&
  “ (DSURootsPreserved parents parents_after) ” &&
  “ (DSUFindResult n roads chosen parents parents_after x x_2) ”
  &&  (intArray.full p n parents_after)
) ∨
(
forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) = x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  TT && emp 
|--
  “ (DSUFindResult n roads chosen parents current_parents x x_2) ”
  &&  emp
)

noncomputable def find_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) = x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  (DSUFindResult n roads chosen parents current_parents x x_2)

noncomputable def find_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (p : Int) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x < n)) (PreH3 : ((0 : Int) <= x_2)) (PreH4 : (x_2 < n)) (PreH5 : (((@Zlength Int) (current_parents)) = n)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH7 : (DSUState n roads chosen parents)) (PreH8 : (DSURootsPreserved parents current_parents)) (PreH9 : (FindProgress n roads chosen x x_2 current_parents)) ,
  (intArray.full p n current_parents)
|--
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= x_2) ” &&
  “ (x_2 < n) ” &&
  “ (((@Zlength Int) (current_parents)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n))) ” &&
  “ (DSUState n roads chosen parents) ” &&
  “ (DSURootsPreserved parents current_parents) ” &&
  “ (FindProgress n roads chosen x x_2 current_parents) ”
  &&  (((p + (x_2 * sizeof(INT)))) # Int |-> ((Znth x_2 current_parents (0 : Int))))
  ** (intArray.missing_i p x_2 (0 : Int) n current_parents)

noncomputable def find_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (p : Int) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) ≠ x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  (intArray.full p n current_parents)
|--
  “ ((Znth x_2 current_parents (0 : Int)) ≠ x_2) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= x_2) ” &&
  “ (x_2 < n) ” &&
  “ (((@Zlength Int) (current_parents)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n))) ” &&
  “ (DSUState n roads chosen parents) ” &&
  “ (DSURootsPreserved parents current_parents) ” &&
  “ (FindProgress n roads chosen x x_2 current_parents) ”
  &&  (((p + (x_2 * sizeof(INT)))) # Int |-> ((Znth x_2 current_parents (0 : Int))))
  ** (intArray.missing_i p x_2 (0 : Int) n current_parents)

noncomputable def find_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (p : Int) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) ≠ x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  (intArray.full p n current_parents)
|--
  “ ((Znth x_2 current_parents (0 : Int)) ≠ x_2) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= x_2) ” &&
  “ (x_2 < n) ” &&
  “ (((@Zlength Int) (current_parents)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n))) ” &&
  “ (DSUState n roads chosen parents) ” &&
  “ (DSURootsPreserved parents current_parents) ” &&
  “ (FindProgress n roads chosen x x_2 current_parents) ”
  &&  (((p + ((Znth x_2 current_parents (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))))
  ** (intArray.missing_i p (Znth x_2 current_parents (0 : Int)) (0 : Int) n current_parents)

noncomputable def find_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (p : Int) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) ≠ x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  (intArray.full p n current_parents)
|--
  “ ((Znth x_2 current_parents (0 : Int)) ≠ x_2) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= x_2) ” &&
  “ (x_2 < n) ” &&
  “ (((@Zlength Int) (current_parents)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n))) ” &&
  “ (DSUState n roads chosen parents) ” &&
  “ (DSURootsPreserved parents current_parents) ” &&
  “ (FindProgress n roads chosen x x_2 current_parents) ”
  &&  (((p + (x_2 * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i p x_2 (0 : Int) n current_parents)

noncomputable def find_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (roads : (List ((Int × Int) × Int))) (chosen : (List Int)) (parents : (List Int)) (p : Int) (x : Int) (current_parents : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((Znth x_2 current_parents (0 : Int)) ≠ x_2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x < n)) (PreH4 : ((0 : Int) <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Int) (current_parents)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n)))) (PreH8 : (DSUState n roads chosen parents)) (PreH9 : (DSURootsPreserved parents current_parents)) (PreH10 : (FindProgress n roads chosen x x_2 current_parents)) ,
  (intArray.full p n ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)))
|--
  “ ((Znth x_2 current_parents (0 : Int)) ≠ x_2) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= x_2) ” &&
  “ (x_2 < n) ” &&
  “ (((@Zlength Int) (current_parents)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i current_parents (0 : Int))) ∧ ((Znth i current_parents (0 : Int)) < n))) ” &&
  “ (DSUState n roads chosen parents) ” &&
  “ (DSURootsPreserved parents current_parents) ” &&
  “ (FindProgress n roads chosen x x_2 current_parents) ”
  &&  (((p + (x_2 * sizeof(INT)))) # Int |-> ((Znth x_2 ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)) (0 : Int))))
  ** (intArray.missing_i p x_2 (0 : Int) n ((@replace_Znth Int) (x_2) ((Znth (Znth x_2 current_parents (0 : Int)) current_parents (0 : Int))) (current_parents)))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1) <= ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength ((Int × Int) × Int)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads __default)))) ∧ ((ztriple_1 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_2 ((Znth i roads __default))))) ∧ ((ztriple_2 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_3 ((Znth i roads __default))))) ∧ ((ztriple_3 ((Znth i roads __default))) <= 1000000000)))) (PreH9 : (Pre n k roads)) (PreH10 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) ,
  ((( &( "closest" ) )) # Int64 |->_)
  ** (EdgeArray.undef_full retval m)
  ** ((( &( "e" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** (EdgeArray.full input m roads)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1) <= ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength ((Int × Int) × Int)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads __default)))) ∧ ((ztriple_1 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_2 ((Znth i roads __default))))) ∧ ((ztriple_2 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_3 ((Znth i roads __default))))) ∧ ((ztriple_3 ((Znth i roads __default))) <= 1000000000)))) (PreH9 : (Pre n k roads)) (PreH10 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) ,
  ((( &( "closest" ) )) # Int64 |->_)
  ** (EdgeArray.undef_full retval m)
  ** ((( &( "e" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** (EdgeArray.full input m roads)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1) <= ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength ((Int × Int) × Int)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads __default)))) ∧ ((ztriple_1 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_2 ((Znth i roads __default))))) ∧ ((ztriple_2 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_3 ((Znth i roads __default))))) ∧ ((ztriple_3 ((Znth i roads __default))) <= 1000000000)))) (PreH9 : (Pre n k roads)) (PreH10 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) ,
  ((( &( "closest" ) )) # Int64 |->_)
  ** (EdgeArray.undef_full retval m)
  ** ((( &( "e" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** (EdgeArray.full input m roads)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1) <= ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength ((Int × Int) × Int)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads __default)))) ∧ ((ztriple_1 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_2 ((Znth i roads __default))))) ∧ ((ztriple_2 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_3 ((Znth i roads __default))))) ∧ ((ztriple_3 ((Znth i roads __default))) <= 1000000000)))) (PreH9 : (Pre n k roads)) (PreH10 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "closest" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** (EdgeArray.undef_full retval m)
  ** ((( &( "e" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** (EdgeArray.full input m roads)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH2 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH3 : (Pre n k roads)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (((ztriple_3 ((Znth i roads __default))) - k) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((ztriple_3 ((Znth i roads __default))) - k)) ”
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH2 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH3 : (Pre n k roads)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (((ztriple_3 ((Znth i roads __default))) - k) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((ztriple_3 ((Znth i roads __default))) - k)) ”
)

noncomputable def solver_safety_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH2 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH3 : (Pre n k roads)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (((ztriple_3 ((Znth i roads __default))) - k) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH2 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH3 : (Pre n k roads)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((-9223372036854775808) <= ((ztriple_3 ((Znth i roads __default))) - k)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH2 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH3 : (Pre n k roads)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((k - (ztriple_3 ((Znth i roads __default)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (k - (ztriple_3 ((Znth i roads __default))))) ”
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH2 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH3 : (Pre n k roads)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((k - (ztriple_3 ((Znth i roads __default)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (k - (ztriple_3 ((Znth i roads __default))))) ”
)

noncomputable def solver_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH2 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH3 : (Pre n k roads)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((k - (ztriple_3 ((Znth i roads __default)))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH2 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH3 : (Pre n k roads)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((-9223372036854775808) <= (k - (ztriple_3 ((Znth i roads __default))))) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (((ztriple_3 ((Znth i roads __default))) - k) < closest)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH3 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH4 : (Pre n k roads)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (((ztriple_3 ((Znth i roads __default))) - k)))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (((ztriple_3 ((Znth i roads __default))) - k) < closest)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH3 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH4 : (Pre n k roads)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (((ztriple_3 ((Znth i roads __default))) - k)))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((k - (ztriple_3 ((Znth i roads __default)))) < closest)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH3 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH4 : (Pre n k roads)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> ((k - (ztriple_3 ((Znth i roads __default))))))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((k - (ztriple_3 ((Znth i roads __default)))) < closest)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH3 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH4 : (Pre n k roads)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> ((k - (ztriple_3 ((Znth i roads __default))))))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (((ztriple_3 ((Znth i roads __default))) - k) >= closest)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH3 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH4 : (Pre n k roads)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (((ztriple_3 ((Znth i roads __default))) - k) >= closest)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH3 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH4 : (Pre n k roads)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((k - (ztriple_3 ((Znth i roads __default)))) >= closest)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH3 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH4 : (Pre n k roads)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((k - (ztriple_3 ((Znth i roads __default)))) >= closest)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH3 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH4 : (Pre n k roads)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (closest : Int) (e : Int) (sorted : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (RoadSortResult roads sorted sorted_raw order)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH9 : ((n - 1) <= m)) (PreH10 : ((0 : Int) <= closest)) (PreH11 : (closest <= 1000000000)) (PreH12 : (ClosestRoadPrefix k roads m closest)) ,
(  ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full retval n)
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** (EdgeArray.full e m sorted)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e)) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_edge" ) ) (fun F =>
ALL left : ((Int × Int) × Int),
ALL right : ((Int × Int) × Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  ((EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (RoadCompareResult left right retval_2) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int)))))) F)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (initialized_parents : (List Int)) (i : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH15 : (((@Zlength Int) (initialized_parents)) = i)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j initialized_parents (0 : Int)) = j))) ,
  (intArray.full p (i + 1) (initialized_parents ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg p (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m sorted_roads)
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (initialized_parents : (List Int)) (i : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH15 : (((@Zlength Int) (initialized_parents)) = i)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j initialized_parents (0 : Int)) = j))) ,
  (intArray.full p (i + 1) (initialized_parents ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg p (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m sorted_roads)
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (initialized_parents : (List Int)) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : ((0 : Int) <= closest)) (PreH8 : (closest <= 1000000000)) (PreH9 : (ClosestRoadPrefix k roads m closest)) (PreH10 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH11 : (((@Zlength Int) (initialized_parents)) = n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((Znth j initialized_parents (0 : Int)) = j) ∧ ((0 : Int) <= (Znth j initialized_parents (0 : Int)))) ∧ ((Znth j initialized_parents (0 : Int)) < n)))) (PreH13 : (DSUState n roads (@List.nil Int) initialized_parents)) ,
  ((( &( "sum" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m sorted_roads)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n initialized_parents)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (initialized_parents : (List Int)) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : ((0 : Int) <= closest)) (PreH8 : (closest <= 1000000000)) (PreH9 : (ClosestRoadPrefix k roads m closest)) (PreH10 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH11 : (((@Zlength Int) (initialized_parents)) = n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((Znth j initialized_parents (0 : Int)) = j) ∧ ((0 : Int) <= (Znth j initialized_parents (0 : Int)))) ∧ ((Znth j initialized_parents (0 : Int)) < n)))) (PreH13 : (DSUState n roads (@List.nil Int) initialized_parents)) ,
  ((( &( "used" ) )) # Int |->_)
  ** ((( &( "sum" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m sorted_roads)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n initialized_parents)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (initialized_parents : (List Int)) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : ((0 : Int) <= closest)) (PreH8 : (closest <= 1000000000)) (PreH9 : (ClosestRoadPrefix k roads m closest)) (PreH10 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH11 : (((@Zlength Int) (initialized_parents)) = n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((Znth j initialized_parents (0 : Int)) = j) ∧ ((0 : Int) <= (Znth j initialized_parents (0 : Int)))) ∧ ((Znth j initialized_parents (0 : Int)) < n)))) (PreH13 : (DSUState n roads (@List.nil Int) initialized_parents)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "used" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "sum" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m sorted_roads)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n initialized_parents)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : ((0 : Int) <= used)) (PreH12 : (used <= (n - 1))) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= (200000 * 1000000000))) (PreH15 : ((0 : Int) <= closest)) (PreH16 : (closest <= 1000000000)) (PreH17 : (((@Zlength Int) (parent)) = n)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH19 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH20 : (ClosestRoadPrefix k roads m closest)) (PreH21 : (DSUState n roads selected parent)) (PreH22 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m sorted_roads)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n parent)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : ((0 : Int) <= used)) (PreH12 : (used <= (n - 1))) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= (200000 * 1000000000))) (PreH15 : ((0 : Int) <= closest)) (PreH16 : (closest <= 1000000000)) (PreH17 : (((@Zlength Int) (parent)) = n)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH19 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH20 : (ClosestRoadPrefix k roads m closest)) (PreH21 : (DSUState n roads selected parent)) (PreH22 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m sorted_roads)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval ≠ retval_2)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < n)) (PreH4 : (((@Zlength Int) (parents_after_2)) = n)) (PreH5 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH6 : (DSURootsPreserved parents_after parents_after_2)) (PreH7 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < n)) (PreH10 : (((@Zlength Int) (parents_after)) = n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH12 : (DSURootsPreserved parent parents_after)) (PreH13 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (Pre n k roads)) (PreH19 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH20 : ((n - 1) <= m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < m)) (PreH23 : ((0 : Int) <= used)) (PreH24 : (used < (n - 1))) (PreH25 : ((0 : Int) <= sum)) (PreH26 : (sum <= (200000 * 1000000000))) (PreH27 : ((0 : Int) <= closest)) (PreH28 : (closest <= 1000000000)) (PreH29 : (((@Zlength Int) (parent)) = n)) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH31 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH32 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH33 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH34 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH35 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH36 : (ClosestRoadPrefix k roads m closest)) (PreH37 : (DSUState n roads selected parent)) (PreH38 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))
  ** ((( &( "b" ) )) # Int |-> (retval_2))
  ** ((( &( "a" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((used + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (used + 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval ≠ retval_2)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < n)) (PreH4 : (((@Zlength Int) (parents_after_2)) = n)) (PreH5 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH6 : (DSURootsPreserved parents_after parents_after_2)) (PreH7 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < n)) (PreH10 : (((@Zlength Int) (parents_after)) = n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH12 : (DSURootsPreserved parent parents_after)) (PreH13 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (Pre n k roads)) (PreH19 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH20 : ((n - 1) <= m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < m)) (PreH23 : ((0 : Int) <= used)) (PreH24 : (used < (n - 1))) (PreH25 : ((0 : Int) <= sum)) (PreH26 : (sum <= (200000 * 1000000000))) (PreH27 : ((0 : Int) <= closest)) (PreH28 : (closest <= 1000000000)) (PreH29 : (((@Zlength Int) (parent)) = n)) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH31 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH32 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH33 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH34 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH35 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH36 : (ClosestRoadPrefix k roads m closest)) (PreH37 : (DSUState n roads selected parent)) (PreH38 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))
  ** ((( &( "b" ) )) # Int |-> (retval_2))
  ** ((( &( "a" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) > k)) (PreH2 : (retval ≠ retval_2)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Int) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2)) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Int) (parents_after)) = n)) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH13 : (DSURootsPreserved parent parents_after)) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads)) (PreH20 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH21 : ((n - 1) <= m)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < m)) (PreH24 : ((0 : Int) <= used)) (PreH25 : (used < (n - 1))) (PreH26 : ((0 : Int) <= sum)) (PreH27 : (sum <= (200000 * 1000000000))) (PreH28 : ((0 : Int) <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Int) (parent)) = n)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest)) (PreH38 : (DSUState n roads selected parent)) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))
  ** ((( &( "b" ) )) # Int |-> (retval_2))
  ** ((( &( "a" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> ((used + 1)))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((sum + ((ztriple_3 ((Znth i sorted_roads __default))) - k)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (sum + ((ztriple_3 ((Znth i sorted_roads __default))) - k))) ”
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) > k)) (PreH2 : (retval ≠ retval_2)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Int) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2)) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Int) (parents_after)) = n)) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH13 : (DSURootsPreserved parent parents_after)) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads)) (PreH20 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH21 : ((n - 1) <= m)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < m)) (PreH24 : ((0 : Int) <= used)) (PreH25 : (used < (n - 1))) (PreH26 : ((0 : Int) <= sum)) (PreH27 : (sum <= (200000 * 1000000000))) (PreH28 : ((0 : Int) <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Int) (parent)) = n)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest)) (PreH38 : (DSUState n roads selected parent)) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))
  ** ((( &( "b" ) )) # Int |-> (retval_2))
  ** ((( &( "a" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> ((used + 1)))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((sum + ((ztriple_3 ((Znth i sorted_roads __default))) - k)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (sum + ((ztriple_3 ((Znth i sorted_roads __default))) - k))) ”
)

noncomputable def solver_safety_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) > k)) (PreH2 : (retval ≠ retval_2)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Int) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2)) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Int) (parents_after)) = n)) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH13 : (DSURootsPreserved parent parents_after)) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads)) (PreH20 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH21 : ((n - 1) <= m)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < m)) (PreH24 : ((0 : Int) <= used)) (PreH25 : (used < (n - 1))) (PreH26 : ((0 : Int) <= sum)) (PreH27 : (sum <= (200000 * 1000000000))) (PreH28 : ((0 : Int) <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Int) (parent)) = n)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest)) (PreH38 : (DSUState n roads selected parent)) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))
  ** ((( &( "b" ) )) # Int |-> (retval_2))
  ** ((( &( "a" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> ((used + 1)))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((sum + ((ztriple_3 ((Znth i sorted_roads __default))) - k)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) > k)) (PreH2 : (retval ≠ retval_2)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Int) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2)) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Int) (parents_after)) = n)) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH13 : (DSURootsPreserved parent parents_after)) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads)) (PreH20 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH21 : ((n - 1) <= m)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < m)) (PreH24 : ((0 : Int) <= used)) (PreH25 : (used < (n - 1))) (PreH26 : ((0 : Int) <= sum)) (PreH27 : (sum <= (200000 * 1000000000))) (PreH28 : ((0 : Int) <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Int) (parent)) = n)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest)) (PreH38 : (DSUState n roads selected parent)) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))
  ** ((( &( "b" ) )) # Int |-> (retval_2))
  ** ((( &( "a" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> ((used + 1)))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((-9223372036854775808) <= (sum + ((ztriple_3 ((Znth i sorted_roads __default))) - k))) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) > k)) (PreH2 : (retval ≠ retval_2)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Int) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2)) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Int) (parents_after)) = n)) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH13 : (DSURootsPreserved parent parents_after)) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads)) (PreH20 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH21 : ((n - 1) <= m)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < m)) (PreH24 : ((0 : Int) <= used)) (PreH25 : (used < (n - 1))) (PreH26 : ((0 : Int) <= sum)) (PreH27 : (sum <= (200000 * 1000000000))) (PreH28 : ((0 : Int) <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Int) (parent)) = n)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest)) (PreH38 : (DSUState n roads selected parent)) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))
  ** ((( &( "b" ) )) # Int |-> (retval_2))
  ** ((( &( "a" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> ((used + 1)))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((ztriple_3 ((Znth i sorted_roads __default))) - k) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((ztriple_3 ((Znth i sorted_roads __default))) - k)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) > k)) (PreH2 : (retval ≠ retval_2)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Int) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2)) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Int) (parents_after)) = n)) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH13 : (DSURootsPreserved parent parents_after)) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads)) (PreH20 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH21 : ((n - 1) <= m)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < m)) (PreH24 : ((0 : Int) <= used)) (PreH25 : (used < (n - 1))) (PreH26 : ((0 : Int) <= sum)) (PreH27 : (sum <= (200000 * 1000000000))) (PreH28 : ((0 : Int) <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Int) (parent)) = n)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest)) (PreH38 : (DSUState n roads selected parent)) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> ((used + 1)))
  ** ((( &( "sum" ) )) # Int64 |-> ((sum + ((ztriple_3 ((Znth i sorted_roads __default))) - k))))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) > k)) (PreH2 : (retval ≠ retval_2)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Int) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2)) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Int) (parents_after)) = n)) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH13 : (DSURootsPreserved parent parents_after)) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads)) (PreH20 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH21 : ((n - 1) <= m)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < m)) (PreH24 : ((0 : Int) <= used)) (PreH25 : (used < (n - 1))) (PreH26 : ((0 : Int) <= sum)) (PreH27 : (sum <= (200000 * 1000000000))) (PreH28 : ((0 : Int) <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Int) (parent)) = n)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest)) (PreH38 : (DSUState n roads selected parent)) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> ((used + 1)))
  ** ((( &( "sum" ) )) # Int64 |-> ((sum + ((ztriple_3 ((Znth i sorted_roads __default))) - k))))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) <= k)) (PreH2 : (retval ≠ retval_2)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Int) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2)) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Int) (parents_after)) = n)) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH13 : (DSURootsPreserved parent parents_after)) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads)) (PreH20 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH21 : ((n - 1) <= m)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < m)) (PreH24 : ((0 : Int) <= used)) (PreH25 : (used < (n - 1))) (PreH26 : ((0 : Int) <= sum)) (PreH27 : (sum <= (200000 * 1000000000))) (PreH28 : ((0 : Int) <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Int) (parent)) = n)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest)) (PreH38 : (DSUState n roads selected parent)) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> ((used + 1)))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) <= k)) (PreH2 : (retval ≠ retval_2)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Int) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2)) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Int) (parents_after)) = n)) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH13 : (DSURootsPreserved parent parents_after)) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads)) (PreH20 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH21 : ((n - 1) <= m)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < m)) (PreH24 : ((0 : Int) <= used)) (PreH25 : (used < (n - 1))) (PreH26 : ((0 : Int) <= sum)) (PreH27 : (sum <= (200000 * 1000000000))) (PreH28 : ((0 : Int) <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Int) (parent)) = n)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest)) (PreH38 : (DSUState n roads selected parent)) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> ((used + 1)))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval = retval_2)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < n)) (PreH4 : (((@Zlength Int) (parents_after_2)) = n)) (PreH5 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH6 : (DSURootsPreserved parents_after parents_after_2)) (PreH7 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < n)) (PreH10 : (((@Zlength Int) (parents_after)) = n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH12 : (DSURootsPreserved parent parents_after)) (PreH13 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (Pre n k roads)) (PreH19 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH20 : ((n - 1) <= m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < m)) (PreH23 : ((0 : Int) <= used)) (PreH24 : (used < (n - 1))) (PreH25 : ((0 : Int) <= sum)) (PreH26 : (sum <= (200000 * 1000000000))) (PreH27 : ((0 : Int) <= closest)) (PreH28 : (closest <= 1000000000)) (PreH29 : (((@Zlength Int) (parent)) = n)) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH31 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH32 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH33 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH34 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH35 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH36 : (ClosestRoadPrefix k roads m closest)) (PreH37 : (DSUState n roads selected parent)) (PreH38 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n parents_after_2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval = retval_2)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < n)) (PreH4 : (((@Zlength Int) (parents_after_2)) = n)) (PreH5 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH6 : (DSURootsPreserved parents_after parents_after_2)) (PreH7 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < n)) (PreH10 : (((@Zlength Int) (parents_after)) = n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH12 : (DSURootsPreserved parent parents_after)) (PreH13 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (Pre n k roads)) (PreH19 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH20 : ((n - 1) <= m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < m)) (PreH23 : ((0 : Int) <= used)) (PreH24 : (used < (n - 1))) (PreH25 : ((0 : Int) <= sum)) (PreH26 : (sum <= (200000 * 1000000000))) (PreH27 : ((0 : Int) <= closest)) (PreH28 : (closest <= 1000000000)) (PreH29 : (((@Zlength Int) (parent)) = n)) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH31 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH32 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH33 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH34 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH35 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH36 : (ClosestRoadPrefix k roads m closest)) (PreH37 : (DSUState n roads selected parent)) (PreH38 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n parents_after_2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (sum ≠ (0 : Int))) (PreH2 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH3 : (Pre n k roads)) (PreH4 : ((0 : Int) <= processed)) (PreH5 : (processed <= m)) (PreH6 : (used = (n - 1))) (PreH7 : ((0 : Int) <= sum)) (PreH8 : (sum <= (200000 * 1000000000))) (PreH9 : ((0 : Int) <= closest)) (PreH10 : (closest <= 1000000000)) (PreH11 : (((@Zlength Int) (parent)) = n)) (PreH12 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH13 : (RoadEncoding sorted_roads sorted_raw)) (PreH14 : (ClosestRoadPrefix k roads m closest)) (PreH15 : (DSUState n roads selected parent)) (PreH16 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH17 : (sum = (0 : Int))) (PreH18 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ False ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (sum = (0 : Int))) (PreH2 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH3 : (Pre n k roads)) (PreH4 : ((0 : Int) <= processed)) (PreH5 : (processed <= m)) (PreH6 : (used = (n - 1))) (PreH7 : ((0 : Int) <= sum)) (PreH8 : (sum <= (200000 * 1000000000))) (PreH9 : ((0 : Int) <= closest)) (PreH10 : (closest <= 1000000000)) (PreH11 : (((@Zlength Int) (parent)) = n)) (PreH12 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH13 : (RoadEncoding sorted_roads sorted_raw)) (PreH14 : (ClosestRoadPrefix k roads m closest)) (PreH15 : (DSUState n roads selected parent)) (PreH16 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH17 : (sum ≠ (0 : Int))) (PreH18 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ False ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1) <= ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength ((Int × Int) × Int)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads __default)))) ∧ ((ztriple_1 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_2 ((Znth i roads __default))))) ∧ ((ztriple_2 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_3 ((Znth i roads __default))))) ∧ ((ztriple_3 ((Znth i roads __default))) <= 1000000000)))) (PreH9 : (Pre n k roads)) (PreH10 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) ,
  (EdgeArray.undef_full retval m)
  ** (EdgeArray.full input m roads)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= (Z.shiftl 1 62)) ” &&
  “ (ClosestRoadPrefix k roads (0 : Int) (Z.shiftl 1 62)) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full retval (0 : Int) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((0 : Int)) (roads)))
  ** (EdgeArray.undef_full (retval + ((0 : Int) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (0 : Int)))
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1) <= ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength ((Int × Int) × Int)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads __default)))) ∧ ((ztriple_1 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_2 ((Znth i roads __default))))) ∧ ((ztriple_2 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_3 ((Znth i roads __default))))) ∧ ((ztriple_3 ((Znth i roads __default))) <= 1000000000)))) (PreH9 : (Pre n k roads)) (PreH10 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) ,
  (EdgeArray.undef_full retval m)
  ** (EdgeArray.full input m roads)
|--
  “ (ClosestRoadPrefix k roads (0 : Int) (Z.shiftl 1 62)) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full retval (0 : Int) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((0 : Int)) (roads)))
  ** (EdgeArray.undef_full (retval + ((0 : Int) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (0 : Int)))
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1) <= ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength ((Int × Int) × Int)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads __default)))) ∧ ((ztriple_1 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_2 ((Znth i roads __default))))) ∧ ((ztriple_2 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_3 ((Znth i roads __default))))) ∧ ((ztriple_3 ((Znth i roads __default))) <= 1000000000)))) (PreH9 : (Pre n k roads)) (PreH10 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) ,
  (EdgeArray.undef_full retval m)
  ** (EdgeArray.full input m roads)
|--
  “ (ClosestRoadPrefix k roads (0 : Int) (Z.shiftl 1 62)) ”

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1) <= ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength ((Int × Int) × Int)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads __default)))) ∧ ((ztriple_1 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_2 ((Znth i roads __default))))) ∧ ((ztriple_2 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_3 ((Znth i roads __default))))) ∧ ((ztriple_3 ((Znth i roads __default))) <= 1000000000)))) (PreH9 : (Pre n k roads)) (PreH10 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) ,
  (EdgeArray.undef_full retval m)
  ** (EdgeArray.full input m roads)
|--
  (EdgeArray.full input m roads)
  ** (EdgeArray.full retval (0 : Int) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((0 : Int)) (roads)))
  ** (EdgeArray.undef_full (retval + ((0 : Int) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (0 : Int)))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** (EdgeArray.undef_full (e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - i))
|--
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ (Pre n k roads) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ (ClosestRoadPrefix k roads i closest) ”
  &&  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |->_)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |->_)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |->_)
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** (EdgeArray.undef_full (e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - i))
|--
  EX x : Int, EX x_2 : Int, EX x_3 : Int,
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ (Pre n k roads) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ (ClosestRoadPrefix k roads i closest) ”
  &&  ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> (x_3))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (x_2))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (x))
  ** (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
)

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (((ztriple_3 ((Znth i roads __default))) - k) < closest)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH3 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH4 : (Pre n k roads)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= ((ztriple_3 ((Znth i roads __default))) - k)) ” &&
  “ (ClosestRoadPrefix k roads (i + 1) ((ztriple_3 ((Znth i roads __default))) - k)) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e (i + 1) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((i + 1)) (roads)))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (i + 1)))
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (ClosestRoadPrefix k roads (i + 1) ((ztriple_3 ((Znth i roads __default))) - k)) ” &&
  “ ((n - 1) <= m) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= k) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= n) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e (i + 1) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((i + 1)) (roads)))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (i + 1)))
)

noncomputable def solver_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (ClosestRoadPrefix k roads (i + 1) ((ztriple_3 ((Znth i roads __default))) - k)) ”

noncomputable def solver_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((n - 1) <= m) ”

noncomputable def solver_entail_wit_3_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (k <= 1000000000) ”

noncomputable def solver_entail_wit_3_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (1 <= k) ”

noncomputable def solver_entail_wit_3_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (n <= 200000) ”

noncomputable def solver_entail_wit_3_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (2 <= n) ”

noncomputable def solver_entail_wit_3_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e (i + 1) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((i + 1)) (roads)))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (i + 1)))

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((k - (ztriple_3 ((Znth i roads __default)))) < closest)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH3 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH4 : (Pre n k roads)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= (k - (ztriple_3 ((Znth i roads __default))))) ” &&
  “ (ClosestRoadPrefix k roads (i + 1) (k - (ztriple_3 ((Znth i roads __default))))) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e (i + 1) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((i + 1)) (roads)))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (i + 1)))
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (ClosestRoadPrefix k roads (i + 1) (k - (ztriple_3 ((Znth i roads __default))))) ” &&
  “ ((n - 1) <= m) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= k) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= n) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e (i + 1) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((i + 1)) (roads)))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (i + 1)))
)

noncomputable def solver_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (ClosestRoadPrefix k roads (i + 1) (k - (ztriple_3 ((Znth i roads __default))))) ”

noncomputable def solver_entail_wit_3_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((n - 1) <= m) ”

noncomputable def solver_entail_wit_3_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (k <= 1000000000) ”

noncomputable def solver_entail_wit_3_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (1 <= k) ”

noncomputable def solver_entail_wit_3_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (n <= 200000) ”

noncomputable def solver_entail_wit_3_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (2 <= n) ”

noncomputable def solver_entail_wit_3_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e (i + 1) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((i + 1)) (roads)))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (i + 1)))

noncomputable def solver_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (((ztriple_3 ((Znth i roads __default))) - k) >= closest)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH3 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH4 : (Pre n k roads)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (ClosestRoadPrefix k roads (i + 1) closest) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e (i + 1) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((i + 1)) (roads)))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (i + 1)))
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (ClosestRoadPrefix k roads (i + 1) closest) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ ((n - 1) <= m) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= k) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= n) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e (i + 1) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((i + 1)) (roads)))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (i + 1)))
)

noncomputable def solver_entail_wit_3_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (ClosestRoadPrefix k roads (i + 1) closest) ”

noncomputable def solver_entail_wit_3_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((0 : Int) <= closest) ”

noncomputable def solver_entail_wit_3_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((n - 1) <= m) ”

noncomputable def solver_entail_wit_3_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (k <= 1000000000) ”

noncomputable def solver_entail_wit_3_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (1 <= k) ”

noncomputable def solver_entail_wit_3_3_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (n <= 200000) ”

noncomputable def solver_entail_wit_3_3_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (2 <= n) ”

noncomputable def solver_entail_wit_3_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads __default))) - k) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) > k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e (i + 1) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((i + 1)) (roads)))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (i + 1)))

noncomputable def solver_entail_wit_3_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((k - (ztriple_3 ((Znth i roads __default)))) >= closest)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH3 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH4 : (Pre n k roads)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (ClosestRoadPrefix k roads (i + 1) closest) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e (i + 1) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((i + 1)) (roads)))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (i + 1)))
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (ClosestRoadPrefix k roads (i + 1) closest) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ ((n - 1) <= m) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= k) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= n) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e (i + 1) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((i + 1)) (roads)))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (i + 1)))
)

noncomputable def solver_entail_wit_3_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (ClosestRoadPrefix k roads (i + 1) closest) ”

noncomputable def solver_entail_wit_3_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((0 : Int) <= closest) ”

noncomputable def solver_entail_wit_3_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ ((n - 1) <= m) ”

noncomputable def solver_entail_wit_3_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (k <= 1000000000) ”

noncomputable def solver_entail_wit_3_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (1 <= k) ”

noncomputable def solver_entail_wit_3_4_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (n <= 200000) ”

noncomputable def solver_entail_wit_3_4_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  “ (2 <= n) ”

noncomputable def solver_entail_wit_3_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads __default))) - 1) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads __default)))) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads __default))) <= k)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH10 : (Pre n k roads)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.missing_i input i (0 : Int) m roads)
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((input + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i roads __default)))))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) ((m - i) - 1))
|--
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e (i + 1) ((@sublist ((Int × Int) × Int)) ((0 : Int)) ((i + 1)) (roads)))
  ** (EdgeArray.undef_full (e + ((i + 1) * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - (i + 1)))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** (EdgeArray.undef_full (e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - i))
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (ClosestRoadPrefix k roads m closest) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m roads)
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** (EdgeArray.undef_full (e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - i))
|--
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (closest <= 1000000000) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m roads)
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** (EdgeArray.undef_full (e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - i))
|--
  “ (ClosestRoadPrefix k roads m closest) ”

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** (EdgeArray.undef_full (e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - i))
|--
  “ (closest <= 1000000000) ”

noncomputable def solver_entail_wit_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (i : Int) (closest : Int) (e : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (ClosestRoadPrefix k roads i closest)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e i ((@sublist ((Int × Int) × Int)) ((0 : Int)) (i) (roads)))
  ** (EdgeArray.undef_full (e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (m - i))
|--
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m roads)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (closest : Int) (e : Int) (sorted : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (RoadSortResult roads sorted sorted_raw order)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH9 : ((n - 1) <= m)) (PreH10 : ((0 : Int) <= closest)) (PreH11 : (closest <= 1000000000)) (PreH12 : (ClosestRoadPrefix k roads m closest)) ,
(  (intArray.undef_full retval n)
  ** (EdgeArray.full e m sorted)
  ** (EdgeArray.full input m roads) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_edge" ) ) (fun F =>
ALL left : ((Int × Int) × Int),
ALL right : ((Int × Int) × Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  ((EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (RoadCompareResult left right retval_2) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int)))))) F)))
|--
  EX sorted_roads : (List ((Int × Int) × Int)), EX sorted_raw_2 : (List Int), EX order_2 : (List Int), EX initialized_parents : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw_2 order_2) ” &&
  “ (((@Zlength Int) (initialized_parents)) = (0 : Int)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (0 : Int))) -> ((Znth j initialized_parents (0 : Int)) = j)) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full retval (0 : Int) initialized_parents)
  ** (intArray.undef_seg retval (0 : Int) n)
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (closest : Int) (sorted : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (RoadSortResult roads sorted sorted_raw order)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH9 : ((n - 1) <= m)) (PreH10 : ((0 : Int) <= closest)) (PreH11 : (closest <= 1000000000)) (PreH12 : (ClosestRoadPrefix k roads m closest)) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_edge" ) ) (fun F =>
ALL left : ((Int × Int) × Int),
ALL right : ((Int × Int) × Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  ((EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (RoadCompareResult left right retval_2) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int)))))) F)))
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (0 : Int))) -> ((Znth j (@List.nil Int) (0 : Int)) = j)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (closest : Int) (sorted : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (RoadSortResult roads sorted sorted_raw order)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH9 : ((n - 1) <= m)) (PreH10 : ((0 : Int) <= closest)) (PreH11 : (closest <= 1000000000)) (PreH12 : (ClosestRoadPrefix k roads m closest)) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < (0 : Int))) -> ((Znth j (@List.nil Int) (0 : Int)) = j))

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (closest : Int) (sorted : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (RoadSortResult roads sorted sorted_raw order)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH9 : ((n - 1) <= m)) (PreH10 : ((0 : Int) <= closest)) (PreH11 : (closest <= 1000000000)) (PreH12 : (ClosestRoadPrefix k roads m closest)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (initialized_parents : (List Int)) (i : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH15 : (((@Zlength Int) (initialized_parents)) = i)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j initialized_parents (0 : Int)) = j))) ,
  (intArray.full p (i + 1) (initialized_parents ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg p (i + 1) n)
  ** (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
|--
  EX sorted_roads_2 : (List ((Int × Int) × Int)), EX sorted_raw_2 : (List Int), EX order_2 : (List Int), EX initialized_parents_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2) ” &&
  “ (((@Zlength Int) (initialized_parents_2)) = (i + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> ((Znth j initialized_parents_2 (0 : Int)) = j)) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads_2)
  ** (intArray.full p (i + 1) initialized_parents_2)
  ** (intArray.undef_seg p (i + 1) n)
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (initialized_parents : (List Int)) (i : Int) (closest : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH15 : (((@Zlength Int) (initialized_parents)) = i)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j initialized_parents (0 : Int)) = j))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (((@Zlength Int) (initialized_parents)) + 1))) -> ((Znth j (initialized_parents ++ (((@Zlength Int) (initialized_parents)) :: (@List.nil Int))) (0 : Int)) = j)) ” &&
  “ (((@Zlength Int) ((initialized_parents ++ (i :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (initialized_parents : (List Int)) (i : Int) (closest : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH15 : (((@Zlength Int) (initialized_parents)) = i)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j initialized_parents (0 : Int)) = j))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < (((@Zlength Int) (initialized_parents)) + 1))) -> ((Znth j (initialized_parents ++ (((@Zlength Int) (initialized_parents)) :: (@List.nil Int))) (0 : Int)) = j))

noncomputable def solver_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (initialized_parents : (List Int)) (i : Int) (closest : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH15 : (((@Zlength Int) (initialized_parents)) = i)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j initialized_parents (0 : Int)) = j))) ,
  (((@Zlength Int) ((initialized_parents ++ (i :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (initialized_parents : (List Int)) (i : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH15 : (((@Zlength Int) (initialized_parents)) = i)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j initialized_parents (0 : Int)) = j))) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full p i initialized_parents)
  ** (intArray.undef_seg p i n)
|--
  EX sorted_roads_2 : (List ((Int × Int) × Int)), EX sorted_raw_2 : (List Int), EX order_2 : (List Int), EX initialized_parents_2 : (List Int),
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2) ” &&
  “ (((@Zlength Int) (initialized_parents_2)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((Znth j initialized_parents_2 (0 : Int)) = j) ∧ ((0 : Int) <= (Znth j initialized_parents_2 (0 : Int)))) ∧ ((Znth j initialized_parents_2 (0 : Int)) < n))) ” &&
  “ (DSUState n roads (@List.nil Int) initialized_parents_2) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads_2)
  ** (intArray.full p n initialized_parents_2)
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (initialized_parents : (List Int)) (i : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH15 : (((@Zlength Int) (initialized_parents)) = i)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j initialized_parents (0 : Int)) = j))) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full p i initialized_parents)
|--
  EX sorted_roads_2 : (List ((Int × Int) × Int)), EX sorted_raw_2 : (List Int), EX order_2 : (List Int), EX initialized_parents_2 : (List Int),
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2) ” &&
  “ (((@Zlength Int) (initialized_parents_2)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((Znth j initialized_parents_2 (0 : Int)) = j) ∧ ((0 : Int) <= (Znth j initialized_parents_2 (0 : Int)))) ∧ ((Znth j initialized_parents_2 (0 : Int)) < n))) ” &&
  “ (DSUState n roads (@List.nil Int) initialized_parents_2) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads_2)
  ** (intArray.full p n initialized_parents_2)
)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (initialized_parents : (List Int)) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : ((0 : Int) <= closest)) (PreH8 : (closest <= 1000000000)) (PreH9 : (ClosestRoadPrefix k roads m closest)) (PreH10 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH11 : (((@Zlength Int) (initialized_parents)) = n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((Znth j initialized_parents (0 : Int)) = j) ∧ ((0 : Int) <= (Znth j initialized_parents (0 : Int)))) ∧ ((Znth j initialized_parents (0 : Int)) < n)))) (PreH13 : (DSUState n roads (@List.nil Int) initialized_parents)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full p n initialized_parents)
|--
  EX sorted_roads_2 : (List ((Int × Int) × Int)), EX sorted_raw_2 : (List Int), EX order_2 : (List Int), EX parent : (List Int), EX selected : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n))) ” &&
  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected parent) ” &&
  “ (KruskalPrefixState n k roads sorted_roads_2 order_2 (0 : Int) selected (0 : Int) (0 : Int)) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads_2)
  ** (intArray.full p n parent)
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (initialized_parents : (List Int)) (closest : Int) ,
forall (PreH1 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : ((0 : Int) <= closest)) (PreH8 : (closest <= 1000000000)) (PreH9 : (ClosestRoadPrefix k roads m closest)) (PreH10 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH11 : (((@Zlength Int) (initialized_parents)) = n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((Znth j initialized_parents (0 : Int)) = j) ∧ ((0 : Int) <= (Znth j initialized_parents (0 : Int)))) ∧ ((Znth j initialized_parents (0 : Int)) < n)))) (PreH13 : (DSUState n roads (@List.nil Int) initialized_parents)) ,
  TT && emp 
|--
  EX sorted_raw_2 : (List Int), EX order_2 : (List Int), EX selected : (List Int),
  “ ((((@Zlength Int) (initialized_parents)) - 1) <= ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (((@Zlength Int) (initialized_parents)) - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (200000 * 1000000000)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (initialized_parents)))) -> (((0 : Int) <= (Znth j initialized_parents (0 : Int))) ∧ ((Znth j initialized_parents (0 : Int)) < ((@Zlength Int) (initialized_parents))))) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw_2 order_2) ” &&
  “ (DSUState ((@Zlength Int) (initialized_parents)) roads selected initialized_parents) ” &&
  “ (KruskalPrefixState ((@Zlength Int) (initialized_parents)) k roads sorted_roads order_2 (0 : Int) selected (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (used < (n - 1))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH9 : ((n - 1) <= m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= used)) (PreH13 : (used <= (n - 1))) (PreH14 : ((0 : Int) <= sum)) (PreH15 : (sum <= (200000 * 1000000000))) (PreH16 : ((0 : Int) <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Int) (parent)) = n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH21 : (ClosestRoadPrefix k roads m closest)) (PreH22 : (DSUState n roads selected parent)) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full p n parent)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used < (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n))) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw order) ” &&
  “ (1 <= (ztriple_1 ((Znth i sorted_roads __default)))) ” &&
  “ ((ztriple_1 ((Znth i sorted_roads __default))) <= n) ” &&
  “ (1 <= (ztriple_2 ((Znth i sorted_roads __default)))) ” &&
  “ ((ztriple_2 ((Znth i sorted_roads __default))) <= n) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected parent) ” &&
  “ (KruskalPrefixState n k roads sorted_roads order i selected used sum) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** (intArray.full p n parent)
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (used < (n - 1))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH9 : ((n - 1) <= m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= used)) (PreH13 : (used <= (n - 1))) (PreH14 : ((0 : Int) <= sum)) (PreH15 : (sum <= (200000 * 1000000000))) (PreH16 : ((0 : Int) <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Int) (parent)) = n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH21 : (ClosestRoadPrefix k roads m closest)) (PreH22 : (DSUState n roads selected parent)) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
|--
  “ ((ztriple_2 ((Znth i sorted_roads __default))) <= n) ” &&
  “ (1 <= (ztriple_2 ((Znth i sorted_roads __default)))) ” &&
  “ ((ztriple_1 ((Znth i sorted_roads __default))) <= n) ” &&
  “ (1 <= (ztriple_1 ((Znth i sorted_roads __default)))) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
)

noncomputable def solver_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (used < (n - 1))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH9 : ((n - 1) <= m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= used)) (PreH13 : (used <= (n - 1))) (PreH14 : ((0 : Int) <= sum)) (PreH15 : (sum <= (200000 * 1000000000))) (PreH16 : ((0 : Int) <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Int) (parent)) = n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH21 : (ClosestRoadPrefix k roads m closest)) (PreH22 : (DSUState n roads selected parent)) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
|--
  “ ((ztriple_2 ((Znth i sorted_roads __default))) <= n) ”

noncomputable def solver_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (used < (n - 1))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH9 : ((n - 1) <= m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= used)) (PreH13 : (used <= (n - 1))) (PreH14 : ((0 : Int) <= sum)) (PreH15 : (sum <= (200000 * 1000000000))) (PreH16 : ((0 : Int) <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Int) (parent)) = n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH21 : (ClosestRoadPrefix k roads m closest)) (PreH22 : (DSUState n roads selected parent)) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
|--
  “ (1 <= (ztriple_2 ((Znth i sorted_roads __default)))) ”

noncomputable def solver_entail_wit_9_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (used < (n - 1))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH9 : ((n - 1) <= m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= used)) (PreH13 : (used <= (n - 1))) (PreH14 : ((0 : Int) <= sum)) (PreH15 : (sum <= (200000 * 1000000000))) (PreH16 : ((0 : Int) <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Int) (parent)) = n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH21 : (ClosestRoadPrefix k roads m closest)) (PreH22 : (DSUState n roads selected parent)) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
|--
  “ ((ztriple_1 ((Znth i sorted_roads __default))) <= n) ”

noncomputable def solver_entail_wit_9_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (used < (n - 1))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH9 : ((n - 1) <= m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= used)) (PreH13 : (used <= (n - 1))) (PreH14 : ((0 : Int) <= sum)) (PreH15 : (sum <= (200000 * 1000000000))) (PreH16 : ((0 : Int) <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Int) (parent)) = n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH21 : (ClosestRoadPrefix k roads m closest)) (PreH22 : (DSUState n roads selected parent)) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
|--
  “ (1 <= (ztriple_1 ((Znth i sorted_roads __default)))) ”

noncomputable def solver_entail_wit_9_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (used < (n - 1))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH9 : ((n - 1) <= m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= used)) (PreH13 : (used <= (n - 1))) (PreH14 : ((0 : Int) <= sum)) (PreH15 : (sum <= (200000 * 1000000000))) (PreH16 : ((0 : Int) <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Int) (parent)) = n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH21 : (ClosestRoadPrefix k roads m closest)) (PreH22 : (DSUState n roads selected parent)) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
|--
  (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))

noncomputable def solver_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) > k)) (PreH2 : (retval ≠ retval_2)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Int) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2)) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Int) (parents_after)) = n)) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH13 : (DSURootsPreserved parent parents_after)) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads)) (PreH20 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH21 : ((n - 1) <= m)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < m)) (PreH24 : ((0 : Int) <= used)) (PreH25 : (used < (n - 1))) (PreH26 : ((0 : Int) <= sum)) (PreH27 : (sum <= (200000 * 1000000000))) (PreH28 : ((0 : Int) <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Int) (parent)) = n)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest)) (PreH38 : (DSUState n roads selected parent)) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))
  ** (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
|--
  EX sorted_roads_2 : (List ((Int × Int) × Int)), EX sorted_raw_2 : (List Int), EX order_2 : (List Int), EX parent_2 : (List Int), EX selected_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= (used + 1)) ” &&
  “ ((used + 1) <= (n - 1)) ” &&
  “ ((0 : Int) <= (sum + ((ztriple_3 ((Znth i sorted_roads __default))) - k))) ” &&
  “ ((sum + ((ztriple_3 ((Znth i sorted_roads __default))) - k)) <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent_2)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent_2 (0 : Int))) ∧ ((Znth j parent_2 (0 : Int)) < n))) ” &&
  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected_2 parent_2) ” &&
  “ (KruskalPrefixState n k roads sorted_roads_2 order_2 (i + 1) selected_2 (used + 1) (sum + ((ztriple_3 ((Znth i sorted_roads __default))) - k))) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads_2)
  ** (intArray.full p n parent_2)
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i sorted_roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i sorted_roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i sorted_roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i sorted_roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i sorted_roads __default))) - 1) >= INT_MIN)) (PreH7 : ((ztriple_3 ((Znth i sorted_roads __default))) > k)) (PreH8 : (retval ≠ retval_2)) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < n)) (PreH11 : (((@Zlength Int) (parents_after_2)) = n)) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH13 : (DSURootsPreserved parents_after parents_after_2)) (PreH14 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH15 : ((0 : Int) <= retval)) (PreH16 : (retval < n)) (PreH17 : (((@Zlength Int) (parents_after)) = n)) (PreH18 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH19 : (DSURootsPreserved parent parents_after)) (PreH20 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH21 : (2 <= n)) (PreH22 : (n <= 200000)) (PreH23 : (1 <= k)) (PreH24 : (k <= 1000000000)) (PreH25 : (Pre n k roads)) (PreH26 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH27 : ((n - 1) <= m)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i < m)) (PreH30 : ((0 : Int) <= used)) (PreH31 : (used < (n - 1))) (PreH32 : ((0 : Int) <= sum)) (PreH33 : (sum <= (200000 * 1000000000))) (PreH34 : ((0 : Int) <= closest)) (PreH35 : (closest <= 1000000000)) (PreH36 : (((@Zlength Int) (parent)) = n)) (PreH37 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH38 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH39 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH40 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH41 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH42 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH43 : (ClosestRoadPrefix k roads m closest)) (PreH44 : (DSUState n roads selected parent)) (PreH45 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
|--
  EX sorted_roads_2 : (List ((Int × Int) × Int)), EX sorted_raw_2 : (List Int), EX order_2 : (List Int), EX selected_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= (used + 1)) ” &&
  “ ((used + 1) <= (n - 1)) ” &&
  “ ((0 : Int) <= (sum + ((ztriple_3 ((Znth i sorted_roads __default))) - k))) ” &&
  “ ((sum + ((ztriple_3 ((Znth i sorted_roads __default))) - k)) <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)) (0 : Int)) < n))) ” &&
  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected_2 ((@replace_Znth Int) (retval) (retval_2) (parents_after_2))) ” &&
  “ (KruskalPrefixState n k roads sorted_roads_2 order_2 (i + 1) selected_2 (used + 1) (sum + ((ztriple_3 ((Znth i sorted_roads __default))) - k))) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads_2)
)

noncomputable def solver_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) <= k)) (PreH2 : (retval ≠ retval_2)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Int) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2)) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Int) (parents_after)) = n)) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH13 : (DSURootsPreserved parent parents_after)) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads)) (PreH20 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH21 : ((n - 1) <= m)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < m)) (PreH24 : ((0 : Int) <= used)) (PreH25 : (used < (n - 1))) (PreH26 : ((0 : Int) <= sum)) (PreH27 : (sum <= (200000 * 1000000000))) (PreH28 : ((0 : Int) <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Int) (parent)) = n)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest)) (PreH38 : (DSUState n roads selected parent)) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))
  ** (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
|--
  EX sorted_roads_2 : (List ((Int × Int) × Int)), EX sorted_raw_2 : (List Int), EX order_2 : (List Int), EX parent_2 : (List Int), EX selected_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= (used + 1)) ” &&
  “ ((used + 1) <= (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent_2)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent_2 (0 : Int))) ∧ ((Znth j parent_2 (0 : Int)) < n))) ” &&
  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected_2 parent_2) ” &&
  “ (KruskalPrefixState n k roads sorted_roads_2 order_2 (i + 1) selected_2 (used + 1) sum) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads_2)
  ** (intArray.full p n parent_2)
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i sorted_roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i sorted_roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i sorted_roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i sorted_roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i sorted_roads __default))) - 1) >= INT_MIN)) (PreH7 : ((ztriple_3 ((Znth i sorted_roads __default))) <= k)) (PreH8 : (retval ≠ retval_2)) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < n)) (PreH11 : (((@Zlength Int) (parents_after_2)) = n)) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH13 : (DSURootsPreserved parents_after parents_after_2)) (PreH14 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH15 : ((0 : Int) <= retval)) (PreH16 : (retval < n)) (PreH17 : (((@Zlength Int) (parents_after)) = n)) (PreH18 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH19 : (DSURootsPreserved parent parents_after)) (PreH20 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH21 : (2 <= n)) (PreH22 : (n <= 200000)) (PreH23 : (1 <= k)) (PreH24 : (k <= 1000000000)) (PreH25 : (Pre n k roads)) (PreH26 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH27 : ((n - 1) <= m)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i < m)) (PreH30 : ((0 : Int) <= used)) (PreH31 : (used < (n - 1))) (PreH32 : ((0 : Int) <= sum)) (PreH33 : (sum <= (200000 * 1000000000))) (PreH34 : ((0 : Int) <= closest)) (PreH35 : (closest <= 1000000000)) (PreH36 : (((@Zlength Int) (parent)) = n)) (PreH37 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH38 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH39 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH40 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH41 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH42 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH43 : (ClosestRoadPrefix k roads m closest)) (PreH44 : (DSUState n roads selected parent)) (PreH45 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
|--
  EX sorted_roads_2 : (List ((Int × Int) × Int)), EX sorted_raw_2 : (List Int), EX order_2 : (List Int), EX selected_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= (used + 1)) ” &&
  “ ((used + 1) <= (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (retval) (retval_2) (parents_after_2)))) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (retval) (retval_2) (parents_after_2)) (0 : Int)) < n))) ” &&
  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected_2 ((@replace_Znth Int) (retval) (retval_2) (parents_after_2))) ” &&
  “ (KruskalPrefixState n k roads sorted_roads_2 order_2 (i + 1) selected_2 (used + 1) sum) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads_2)
)

noncomputable def solver_entail_wit_10_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval = retval_2)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < n)) (PreH4 : (((@Zlength Int) (parents_after_2)) = n)) (PreH5 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH6 : (DSURootsPreserved parents_after parents_after_2)) (PreH7 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < n)) (PreH10 : (((@Zlength Int) (parents_after)) = n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH12 : (DSURootsPreserved parent parents_after)) (PreH13 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (Pre n k roads)) (PreH19 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH20 : ((n - 1) <= m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < m)) (PreH23 : ((0 : Int) <= used)) (PreH24 : (used < (n - 1))) (PreH25 : ((0 : Int) <= sum)) (PreH26 : (sum <= (200000 * 1000000000))) (PreH27 : ((0 : Int) <= closest)) (PreH28 : (closest <= 1000000000)) (PreH29 : (((@Zlength Int) (parent)) = n)) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH31 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH32 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH33 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH34 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH35 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH36 : (ClosestRoadPrefix k roads m closest)) (PreH37 : (DSUState n roads selected parent)) (PreH38 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n parents_after_2)
  ** (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
|--
  EX sorted_roads_2 : (List ((Int × Int) × Int)), EX sorted_raw_2 : (List Int), EX order_2 : (List Int), EX parent_2 : (List Int), EX selected_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent_2)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent_2 (0 : Int))) ∧ ((Znth j parent_2 (0 : Int)) < n))) ” &&
  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected_2 parent_2) ” &&
  “ (KruskalPrefixState n k roads sorted_roads_2 order_2 (i + 1) selected_2 used sum) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads_2)
  ** (intArray.full p n parent_2)
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) <= 9223372036854775807)) (PreH2 : ((ztriple_3 ((Znth i sorted_roads __default))) >= (-9223372036854775808))) (PreH3 : (((ztriple_2 ((Znth i sorted_roads __default))) - 1) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i sorted_roads __default))) - 1) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i sorted_roads __default))) - 1) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i sorted_roads __default))) - 1) >= INT_MIN)) (PreH7 : (retval = retval_2)) (PreH8 : ((0 : Int) <= retval_2)) (PreH9 : (retval_2 < n)) (PreH10 : (((@Zlength Int) (parents_after_2)) = n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH12 : (DSURootsPreserved parents_after parents_after_2)) (PreH13 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH14 : ((0 : Int) <= retval)) (PreH15 : (retval < n)) (PreH16 : (((@Zlength Int) (parents_after)) = n)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH18 : (DSURootsPreserved parent parents_after)) (PreH19 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (1 <= k)) (PreH23 : (k <= 1000000000)) (PreH24 : (Pre n k roads)) (PreH25 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH26 : ((n - 1) <= m)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i < m)) (PreH29 : ((0 : Int) <= used)) (PreH30 : (used < (n - 1))) (PreH31 : ((0 : Int) <= sum)) (PreH32 : (sum <= (200000 * 1000000000))) (PreH33 : ((0 : Int) <= closest)) (PreH34 : (closest <= 1000000000)) (PreH35 : (((@Zlength Int) (parent)) = n)) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH37 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH38 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH39 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH40 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH41 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH42 : (ClosestRoadPrefix k roads m closest)) (PreH43 : (DSUState n roads selected parent)) (PreH44 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
|--
  EX sorted_roads_2 : (List ((Int × Int) × Int)), EX sorted_raw_2 : (List Int), EX order_2 : (List Int), EX selected_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parents_after_2)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parents_after_2 (0 : Int))) ∧ ((Znth j parents_after_2 (0 : Int)) < n))) ” &&
  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected_2 parents_after_2) ” &&
  “ (KruskalPrefixState n k roads sorted_roads_2 order_2 (i + 1) selected_2 used sum) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads_2)
)

noncomputable def solver_entail_wit_11_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : ((0 : Int) <= used)) (PreH12 : (used <= (n - 1))) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= (200000 * 1000000000))) (PreH15 : ((0 : Int) <= closest)) (PreH16 : (closest <= 1000000000)) (PreH17 : (((@Zlength Int) (parent)) = n)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH19 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH20 : (ClosestRoadPrefix k roads m closest)) (PreH21 : (DSUState n roads selected parent)) (PreH22 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full p n parent)
|--
  (EX processed : Int,
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ (Pre n k roads) ” &&
  “ ((0 : Int) <= processed) ” &&
  “ (processed <= m) ” &&
  “ (used = (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw order) ” &&
  “ (RoadEncoding sorted_roads sorted_raw) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected parent) ” &&
  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum) ” &&
  “ (sum ≠ (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full p n parent)
  ** (intArray.undef_seg p n n))
  ||
  (EX processed : Int,
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ (Pre n k roads) ” &&
  “ ((0 : Int) <= processed) ” &&
  “ (processed <= m) ” &&
  “ (used = (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw order) ” &&
  “ (RoadEncoding sorted_roads sorted_raw) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected parent) ” &&
  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum) ” &&
  “ (sum = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full p n parent)
  ** (intArray.undef_seg p n n))

noncomputable def solver_entail_wit_11_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (used >= (n - 1))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads)) (PreH8 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH9 : ((n - 1) <= m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= used)) (PreH13 : (used <= (n - 1))) (PreH14 : ((0 : Int) <= sum)) (PreH15 : (sum <= (200000 * 1000000000))) (PreH16 : ((0 : Int) <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Int) (parent)) = n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH21 : (ClosestRoadPrefix k roads m closest)) (PreH22 : (DSUState n roads selected parent)) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full p n parent)
|--
  (EX processed : Int,
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ (Pre n k roads) ” &&
  “ ((0 : Int) <= processed) ” &&
  “ (processed <= m) ” &&
  “ (used = (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw order) ” &&
  “ (RoadEncoding sorted_roads sorted_raw) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected parent) ” &&
  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum) ” &&
  “ (sum ≠ (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full p n parent)
  ** (intArray.undef_seg p n n))
  ||
  (EX processed : Int,
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ (Pre n k roads) ” &&
  “ ((0 : Int) <= processed) ” &&
  “ (processed <= m) ” &&
  “ (used = (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw order) ” &&
  “ (RoadEncoding sorted_roads sorted_raw) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected parent) ” &&
  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum) ” &&
  “ (sum = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest) ”
  &&  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full p n parent)
  ** (intArray.undef_seg p n n))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) ,
forall (PreH1 : (sum ≠ (0 : Int))) (PreH2 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH3 : (Pre n k roads)) (PreH4 : ((0 : Int) <= processed)) (PreH5 : (processed <= m)) (PreH6 : (used = (n - 1))) (PreH7 : ((0 : Int) <= sum)) (PreH8 : (sum <= (200000 * 1000000000))) (PreH9 : ((0 : Int) <= closest)) (PreH10 : (closest <= 1000000000)) (PreH11 : (((@Zlength Int) (parent)) = n)) (PreH12 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH13 : (RoadEncoding sorted_roads sorted_raw)) (PreH14 : (ClosestRoadPrefix k roads m closest)) (PreH15 : (DSUState n roads selected parent)) (PreH16 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH17 : (sum ≠ (0 : Int))) (PreH18 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum)) ,
  (EdgeArray.full input m roads)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum) ”
  &&  (EdgeArray.full input m roads)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) ,
forall (PreH1 : (sum = (0 : Int))) (PreH2 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH3 : (Pre n k roads)) (PreH4 : ((0 : Int) <= processed)) (PreH5 : (processed <= m)) (PreH6 : (used = (n - 1))) (PreH7 : ((0 : Int) <= sum)) (PreH8 : (sum <= (200000 * 1000000000))) (PreH9 : ((0 : Int) <= closest)) (PreH10 : (closest <= 1000000000)) (PreH11 : (((@Zlength Int) (parent)) = n)) (PreH12 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH13 : (RoadEncoding sorted_roads sorted_raw)) (PreH14 : (ClosestRoadPrefix k roads m closest)) (PreH15 : (DSUState n roads selected parent)) (PreH16 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH17 : (sum = (0 : Int))) (PreH18 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest)) ,
  (EdgeArray.full input m roads)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest) ”
  &&  (EdgeArray.full input m roads)

noncomputable def solver_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (EdgeAllocationFits m)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : ((n - 1) <= ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength ((Int × Int) × Int)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads __default)))) ∧ ((ztriple_1 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_2 ((Znth i roads __default))))) ∧ ((ztriple_2 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_3 ((Znth i roads __default))))) ∧ ((ztriple_3 ((Znth i roads __default))) <= 1000000000)))) (PreH8 : (Pre n k roads)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) ,
  ((( &( "e" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** (EdgeArray.full input m roads)
|--
  “ (EdgeAllocationSize (unsigned_last_nbits ((m * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (32)) m) ”
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (EdgeAllocationFits m)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : ((n - 1) <= ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength ((Int × Int) × Int)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads __default)))) ∧ ((ztriple_1 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_2 ((Znth i roads __default))))) ∧ ((ztriple_2 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_3 ((Znth i roads __default))))) ∧ ((ztriple_3 ((Znth i roads __default))) <= 1000000000)))) (PreH14 : (Pre n k roads)) (PreH15 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) ,
  ((( &( "e" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** (EdgeArray.full input m roads)
|--
  “ (EdgeAllocationSize (unsigned_last_nbits ((m * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (32)) m) ”
)

noncomputable def solver_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (EdgeAllocationFits m)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : ((n - 1) <= ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength ((Int × Int) × Int)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads __default)))) ∧ ((ztriple_1 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_2 ((Znth i roads __default))))) ∧ ((ztriple_2 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_3 ((Znth i roads __default))))) ∧ ((ztriple_3 ((Znth i roads __default))) <= 1000000000)))) (PreH14 : (Pre n k roads)) (PreH15 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) ,
  ((( &( "e" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** (EdgeArray.full input m roads)
|--
  “ (EdgeAllocationSize (unsigned_last_nbits ((m * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (32)) m) ”

noncomputable def solver_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (EdgeAllocationFits m)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : ((n - 1) <= ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength ((Int × Int) × Int)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads __default)))) ∧ ((ztriple_1 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_2 ((Znth i roads __default))))) ∧ ((ztriple_2 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_3 ((Znth i roads __default))))) ∧ ((ztriple_3 ((Znth i roads __default))) <= 1000000000)))) (PreH8 : (Pre n k roads)) (PreH9 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) ,
  (EdgeArray.full input m roads)
|--
  “ ((0 : Int) <= m) ” &&
  “ (EdgeAllocationSize (unsigned_last_nbits ((m * sizeof(struct "anonymous P059_1468J_road_reform struct 1"))) (32)) m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (EdgeAllocationFits m) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ ((n - 1) <= ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength ((Int × Int) × Int)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads __default)))) ∧ ((ztriple_1 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_2 ((Znth i roads __default))))) ∧ ((ztriple_2 ((Znth i roads __default))) <= n)) ∧ (1 <= (ztriple_3 ((Znth i roads __default))))) ∧ ((ztriple_3 ((Znth i roads __default))) <= 1000000000))) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ”
  &&  (EdgeArray.full input m roads)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_1_pure (programVariables := programVariables) -> solver_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (closest : Int) (e : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre n k roads)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH7 : ((n - 1) <= m)) (PreH8 : ((0 : Int) <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (ClosestRoadPrefix k roads m closest)) ,
(  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m roads) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_edge" ) ) (fun F =>
ALL left : ((Int × Int) × Int),
ALL right : ((Int × Int) × Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  ((EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (RoadCompareResult left right retval) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int)))))) F)))
|--
  “ (EdgeAllocationSize sizeof(struct "anonymous P059_1468J_road_reform struct 1") 1) ”
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (closest : Int) (e : Int) ,
forall (PreH1 : (closest <= 9223372036854775807)) (PreH2 : (k <= 9223372036854775807)) (PreH3 : (closest >= (-9223372036854775808))) (PreH4 : (k >= (-9223372036854775808))) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (Pre n k roads)) (PreH14 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH15 : ((n - 1) <= m)) (PreH16 : ((0 : Int) <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (ClosestRoadPrefix k roads m closest)) ,
(  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m roads) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_edge" ) ) (fun F =>
ALL left : ((Int × Int) × Int),
ALL right : ((Int × Int) × Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  ((EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (RoadCompareResult left right retval) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int)))))) F)))
|--
  “ (EdgeAllocationSize sizeof(struct "anonymous P059_1468J_road_reform struct 1") 1) ”
)

noncomputable def solver_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (closest : Int) (e : Int) ,
forall (PreH1 : (closest <= 9223372036854775807)) (PreH2 : (k <= 9223372036854775807)) (PreH3 : (closest >= (-9223372036854775808))) (PreH4 : (k >= (-9223372036854775808))) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (Pre n k roads)) (PreH14 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH15 : ((n - 1) <= m)) (PreH16 : ((0 : Int) <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (ClosestRoadPrefix k roads m closest)) ,
(  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m roads) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_edge" ) ) (fun F =>
ALL left : ((Int × Int) × Int),
ALL right : ((Int × Int) × Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  ((EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (RoadCompareResult left right retval) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int)))))) F)))
|--
  “ (EdgeAllocationSize sizeof(struct "anonymous P059_1468J_road_reform struct 1") 1) ”

noncomputable def solver_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (closest : Int) (e : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre n k roads)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH7 : ((n - 1) <= m)) (PreH8 : ((0 : Int) <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (ClosestRoadPrefix k roads m closest)) ,
(  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m roads) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_edge" ) ) (fun F =>
ALL left : ((Int × Int) × Int),
ALL right : ((Int × Int) × Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  ((EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (RoadCompareResult left right retval) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int)))))) F)))
|--
(  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ (EdgeAllocationSize sizeof(struct "anonymous P059_1468J_road_reform struct 1") 1) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (ClosestRoadPrefix k roads m closest) ”
  &&  (EdgeArray.full e m roads)
  ** (EdgeArray.full input m roads) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_edge" ) ) (fun F =>
ALL left : ((Int × Int) × Int),
ALL right : ((Int × Int) × Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  ((EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (RoadCompareResult left right retval) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int)))))) F)))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_2_pure (programVariables := programVariables) -> solver_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (closest : Int) (e : Int) (sorted : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) ,
forall (PreH1 : (RoadSortResult roads sorted sorted_raw order)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= closest)) (PreH10 : (closest <= 1000000000)) (PreH11 : (ClosestRoadPrefix k roads m closest)) ,
(  (EdgeArray.full e m sorted)
  ** (EdgeArray.full input m roads) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_edge" ) ) (fun F =>
ALL left : ((Int × Int) × Int),
ALL right : ((Int × Int) × Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  ((EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (RoadCompareResult left right retval) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int)))))) F)))
|--
(  “ ((0 : Int) <= n) ” &&
  “ ((n * sizeof(INT)) = (n * sizeof(INT))) ” &&
  “ (RoadSortResult roads sorted sorted_raw order) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (ClosestRoadPrefix k roads m closest) ”
  &&  (EdgeArray.full e m sorted)
  ** (EdgeArray.full input m roads) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_edge" ) ) (fun F =>
ALL left : ((Int × Int) × Int),
ALL right : ((Int × Int) × Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  ((EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int))))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (RoadCompareResult left right retval) ”
  &&  (EdgeArray.full x 1 (left :: (@List.nil ((Int × Int) × Int))))
  ** (EdgeArray.full y 1 (right :: (@List.nil ((Int × Int) × Int)))))) F)))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (initialized_parents : (List Int)) (i : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads)) (PreH7 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH8 : ((n - 1) <= m)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH15 : (((@Zlength Int) (initialized_parents)) = i)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j initialized_parents (0 : Int)) = j))) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full p i initialized_parents)
  ** (intArray.undef_seg p i n)
|--
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw order) ” &&
  “ (((@Zlength Int) (initialized_parents)) = i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j initialized_parents (0 : Int)) = j)) ”
  &&  (((p + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg p (i + 1) n)
  ** (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full p i initialized_parents)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre n k roads)) (PreH6 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH7 : ((n - 1) <= m)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < m)) (PreH10 : ((0 : Int) <= used)) (PreH11 : (used < (n - 1))) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= (200000 * 1000000000))) (PreH14 : ((0 : Int) <= closest)) (PreH15 : (closest <= 1000000000)) (PreH16 : (((@Zlength Int) (parent)) = n)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH18 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH19 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH20 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH21 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH22 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH23 : (ClosestRoadPrefix k roads m closest)) (PreH24 : (DSUState n roads selected parent)) (PreH25 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** (intArray.full p n parent)
|--
  “ ((0 : Int) <= ((ztriple_1 ((Znth i sorted_roads __default))) - 1)) ” &&
  “ (((ztriple_1 ((Znth i sorted_roads __default))) - 1) < n) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parent (0 : Int))) ∧ ((Znth i_2 parent (0 : Int)) < n))) ” &&
  “ (DSUState n roads selected parent) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used < (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n))) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw order) ” &&
  “ (1 <= (ztriple_1 ((Znth i sorted_roads __default)))) ” &&
  “ ((ztriple_1 ((Znth i sorted_roads __default))) <= n) ” &&
  “ (1 <= (ztriple_2 ((Znth i sorted_roads __default)))) ” &&
  “ ((ztriple_2 ((Znth i sorted_roads __default))) <= n) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected parent) ” &&
  “ (KruskalPrefixState n k roads sorted_roads order i selected used sum) ”
  &&  (intArray.full p n parent)
  ** (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))

noncomputable def solver_partial_solve_wit_6_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < n)) (PreH3 : (((@Zlength Int) (parents_after)) = n)) (PreH4 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH5 : (DSURootsPreserved parent parents_after)) (PreH6 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (Pre n k roads)) (PreH12 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH13 : ((n - 1) <= m)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < m)) (PreH16 : ((0 : Int) <= used)) (PreH17 : (used < (n - 1))) (PreH18 : ((0 : Int) <= sum)) (PreH19 : (sum <= (200000 * 1000000000))) (PreH20 : ((0 : Int) <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Int) (parent)) = n)) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH24 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH25 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH26 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH27 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH28 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH29 : (ClosestRoadPrefix k roads m closest)) (PreH30 : (DSUState n roads selected parent)) (PreH31 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  ((( &( "b" ) )) # Int |->_)
  ** (intArray.full p n parents_after)
  ** ((( &( "a" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (DSUState n roads selected parents_after) ”
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) <= 9223372036854775807)) (PreH2 : (closest <= 9223372036854775807)) (PreH3 : (sum <= 9223372036854775807)) (PreH4 : (k <= 9223372036854775807)) (PreH5 : ((ztriple_3 ((Znth i sorted_roads __default))) >= (-9223372036854775808))) (PreH6 : (closest >= (-9223372036854775808))) (PreH7 : (sum >= (-9223372036854775808))) (PreH8 : (k >= (-9223372036854775808))) (PreH9 : (((ztriple_2 ((Znth i sorted_roads __default))) - 1) <= INT_MAX)) (PreH10 : (((ztriple_1 ((Znth i sorted_roads __default))) - 1) <= INT_MAX)) (PreH11 : (used <= INT_MAX)) (PreH12 : (i <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (retval <= INT_MAX)) (PreH16 : (((ztriple_2 ((Znth i sorted_roads __default))) - 1) >= INT_MIN)) (PreH17 : (((ztriple_1 ((Znth i sorted_roads __default))) - 1) >= INT_MIN)) (PreH18 : (used >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (m >= INT_MIN)) (PreH21 : (n >= INT_MIN)) (PreH22 : (retval >= INT_MIN)) (PreH23 : ((0 : Int) <= retval)) (PreH24 : (retval < n)) (PreH25 : (((@Zlength Int) (parents_after)) = n)) (PreH26 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH27 : (DSURootsPreserved parent parents_after)) (PreH28 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH29 : (2 <= n)) (PreH30 : (n <= 200000)) (PreH31 : (1 <= k)) (PreH32 : (k <= 1000000000)) (PreH33 : (Pre n k roads)) (PreH34 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH35 : ((n - 1) <= m)) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i < m)) (PreH38 : ((0 : Int) <= used)) (PreH39 : (used < (n - 1))) (PreH40 : ((0 : Int) <= sum)) (PreH41 : (sum <= (200000 * 1000000000))) (PreH42 : ((0 : Int) <= closest)) (PreH43 : (closest <= 1000000000)) (PreH44 : (((@Zlength Int) (parent)) = n)) (PreH45 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH46 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH47 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH48 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH49 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH50 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH51 : (ClosestRoadPrefix k roads m closest)) (PreH52 : (DSUState n roads selected parent)) (PreH53 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  ((( &( "b" ) )) # Int |->_)
  ** (intArray.full p n parents_after)
  ** ((( &( "a" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (DSUState n roads selected parents_after) ”
)

noncomputable def solver_partial_solve_wit_6_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((ztriple_3 ((Znth i sorted_roads __default))) <= 9223372036854775807)) (PreH2 : (closest <= 9223372036854775807)) (PreH3 : (sum <= 9223372036854775807)) (PreH4 : (k <= 9223372036854775807)) (PreH5 : ((ztriple_3 ((Znth i sorted_roads __default))) >= (-9223372036854775808))) (PreH6 : (closest >= (-9223372036854775808))) (PreH7 : (sum >= (-9223372036854775808))) (PreH8 : (k >= (-9223372036854775808))) (PreH9 : (((ztriple_2 ((Znth i sorted_roads __default))) - 1) <= INT_MAX)) (PreH10 : (((ztriple_1 ((Znth i sorted_roads __default))) - 1) <= INT_MAX)) (PreH11 : (used <= INT_MAX)) (PreH12 : (i <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (retval <= INT_MAX)) (PreH16 : (((ztriple_2 ((Znth i sorted_roads __default))) - 1) >= INT_MIN)) (PreH17 : (((ztriple_1 ((Znth i sorted_roads __default))) - 1) >= INT_MIN)) (PreH18 : (used >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (m >= INT_MIN)) (PreH21 : (n >= INT_MIN)) (PreH22 : (retval >= INT_MIN)) (PreH23 : ((0 : Int) <= retval)) (PreH24 : (retval < n)) (PreH25 : (((@Zlength Int) (parents_after)) = n)) (PreH26 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH27 : (DSURootsPreserved parent parents_after)) (PreH28 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH29 : (2 <= n)) (PreH30 : (n <= 200000)) (PreH31 : (1 <= k)) (PreH32 : (k <= 1000000000)) (PreH33 : (Pre n k roads)) (PreH34 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH35 : ((n - 1) <= m)) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i < m)) (PreH38 : ((0 : Int) <= used)) (PreH39 : (used < (n - 1))) (PreH40 : ((0 : Int) <= sum)) (PreH41 : (sum <= (200000 * 1000000000))) (PreH42 : ((0 : Int) <= closest)) (PreH43 : (closest <= 1000000000)) (PreH44 : (((@Zlength Int) (parent)) = n)) (PreH45 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH46 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH47 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH48 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH49 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH50 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH51 : (ClosestRoadPrefix k roads m closest)) (PreH52 : (DSUState n roads selected parent)) (PreH53 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  ((( &( "b" ) )) # Int |->_)
  ** (intArray.full p n parents_after)
  ** ((( &( "a" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (DSUState n roads selected parents_after) ”

noncomputable def solver_partial_solve_wit_6_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < n)) (PreH3 : (((@Zlength Int) (parents_after)) = n)) (PreH4 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH5 : (DSURootsPreserved parent parents_after)) (PreH6 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (Pre n k roads)) (PreH12 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH13 : ((n - 1) <= m)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < m)) (PreH16 : ((0 : Int) <= used)) (PreH17 : (used < (n - 1))) (PreH18 : ((0 : Int) <= sum)) (PreH19 : (sum <= (200000 * 1000000000))) (PreH20 : ((0 : Int) <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Int) (parent)) = n)) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH24 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH25 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH26 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH27 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH28 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH29 : (ClosestRoadPrefix k roads m closest)) (PreH30 : (DSUState n roads selected parent)) (PreH31 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n parents_after)
  ** (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
|--
  “ ((0 : Int) <= ((ztriple_2 ((Znth i sorted_roads __default))) - 1)) ” &&
  “ (((ztriple_2 ((Znth i sorted_roads __default))) - 1) < n) ” &&
  “ (((@Zlength Int) (parents_after)) = n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n))) ” &&
  “ (DSUState n roads selected parents_after) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < n) ” &&
  “ (((@Zlength Int) (parents_after)) = n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n))) ” &&
  “ (DSURootsPreserved parent parents_after) ” &&
  “ (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used < (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n))) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw order) ” &&
  “ (1 <= (ztriple_1 ((Znth i sorted_roads __default)))) ” &&
  “ ((ztriple_1 ((Znth i sorted_roads __default))) <= n) ” &&
  “ (1 <= (ztriple_2 ((Znth i sorted_roads __default)))) ” &&
  “ ((ztriple_2 ((Znth i sorted_roads __default))) <= n) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected parent) ” &&
  “ (KruskalPrefixState n k roads sorted_roads order i selected used sum) ”
  &&  (intArray.full p n parents_after)
  ** (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_6_pure (programVariables := programVariables) -> solver_partial_solve_wit_6_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (i : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) (retval : Int) (parents_after : (List Int)) (retval_2 : Int) (parents_after_2 : (List Int)) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval ≠ retval_2)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < n)) (PreH4 : (((@Zlength Int) (parents_after_2)) = n)) (PreH5 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n)))) (PreH6 : (DSURootsPreserved parents_after parents_after_2)) (PreH7 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < n)) (PreH10 : (((@Zlength Int) (parents_after)) = n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n)))) (PreH12 : (DSURootsPreserved parent parents_after)) (PreH13 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (Pre n k roads)) (PreH19 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH20 : ((n - 1) <= m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < m)) (PreH23 : ((0 : Int) <= used)) (PreH24 : (used < (n - 1))) (PreH25 : ((0 : Int) <= sum)) (PreH26 : (sum <= (200000 * 1000000000))) (PreH27 : ((0 : Int) <= closest)) (PreH28 : (closest <= 1000000000)) (PreH29 : (((@Zlength Int) (parent)) = n)) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n)))) (PreH31 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH32 : (1 <= (ztriple_1 ((Znth i sorted_roads __default))))) (PreH33 : ((ztriple_1 ((Znth i sorted_roads __default))) <= n)) (PreH34 : (1 <= (ztriple_2 ((Znth i sorted_roads __default))))) (PreH35 : ((ztriple_2 ((Znth i sorted_roads __default))) <= n)) (PreH36 : (ClosestRoadPrefix k roads m closest)) (PreH37 : (DSUState n roads selected parent)) (PreH38 : (KruskalPrefixState n k roads sorted_roads order i selected used sum)) ,
  (intArray.full p n parents_after_2)
  ** (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))
|--
  “ (retval ≠ retval_2) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < n) ” &&
  “ (((@Zlength Int) (parents_after_2)) = n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after_2 (0 : Int))) ∧ ((Znth i_2 parents_after_2 (0 : Int)) < n))) ” &&
  “ (DSURootsPreserved parents_after parents_after_2) ” &&
  “ (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads __default))) - 1) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < n) ” &&
  “ (((@Zlength Int) (parents_after)) = n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 parents_after (0 : Int))) ∧ ((Znth i_2 parents_after (0 : Int)) < n))) ” &&
  “ (DSURootsPreserved parent parents_after) ” &&
  “ (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads __default))) - 1) retval) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre n k roads) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ ((n - 1) <= m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used < (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j parent (0 : Int))) ∧ ((Znth j parent (0 : Int)) < n))) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw order) ” &&
  “ (1 <= (ztriple_1 ((Znth i sorted_roads __default)))) ” &&
  “ ((ztriple_1 ((Znth i sorted_roads __default))) <= n) ” &&
  “ (1 <= (ztriple_2 ((Znth i sorted_roads __default)))) ” &&
  “ ((ztriple_2 ((Znth i sorted_roads __default))) <= n) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected parent) ” &&
  “ (KruskalPrefixState n k roads sorted_roads order i selected used sum) ”
  &&  (((p + (retval * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i p retval (0 : Int) n parents_after_2)
  ** (EdgeArray.full input m roads)
  ** (EdgeArray.missing_i e i (0 : Int) m sorted_roads)
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "u")) # Int |-> (((ztriple_1 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "v")) # Int |-> (((ztriple_2 ((Znth i sorted_roads __default))) - 1)))
  ** ((&((((e + (i * sizeof(struct "anonymous P059_1468J_road_reform struct 1")))) # struct "anonymous P059_1468J_road_reform struct 1") ->ₛ "w")) # Int64 |-> ((ztriple_3 ((Znth i sorted_roads __default)))))

noncomputable def solver_partial_solve_wit_8_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH2 : (Pre n k roads)) (PreH3 : ((0 : Int) <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1))) (PreH6 : ((0 : Int) <= sum)) (PreH7 : (sum <= (200000 * 1000000000))) (PreH8 : ((0 : Int) <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Int) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH12 : (RoadEncoding sorted_roads sorted_raw)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (DSUState n roads selected parent)) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH16 : (sum ≠ (0 : Int))) (PreH17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m sorted_roads)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n parent)
  ** (intArray.undef_seg p n n)
|--
  “ (((@Zlength ((Int × Int) × Int)) (sorted_roads)) = m) ”
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (closest <= 9223372036854775807)) (PreH2 : (sum <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (closest >= (-9223372036854775808))) (PreH5 : (sum >= (-9223372036854775808))) (PreH6 : (k >= (-9223372036854775808))) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH14 : (Pre n k roads)) (PreH15 : ((0 : Int) <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1))) (PreH18 : ((0 : Int) <= sum)) (PreH19 : (sum <= (200000 * 1000000000))) (PreH20 : ((0 : Int) <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Int) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH24 : (RoadEncoding sorted_roads sorted_raw)) (PreH25 : (ClosestRoadPrefix k roads m closest)) (PreH26 : (DSUState n roads selected parent)) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH28 : (sum ≠ (0 : Int))) (PreH29 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m sorted_roads)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n parent)
|--
  “ (((@Zlength ((Int × Int) × Int)) (sorted_roads)) = m) ”
)

noncomputable def solver_partial_solve_wit_8_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (closest <= 9223372036854775807)) (PreH2 : (sum <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (closest >= (-9223372036854775808))) (PreH5 : (sum >= (-9223372036854775808))) (PreH6 : (k >= (-9223372036854775808))) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH14 : (Pre n k roads)) (PreH15 : ((0 : Int) <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1))) (PreH18 : ((0 : Int) <= sum)) (PreH19 : (sum <= (200000 * 1000000000))) (PreH20 : ((0 : Int) <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Int) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH24 : (RoadEncoding sorted_roads sorted_raw)) (PreH25 : (ClosestRoadPrefix k roads m closest)) (PreH26 : (DSUState n roads selected parent)) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH28 : (sum ≠ (0 : Int))) (PreH29 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m sorted_roads)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n parent)
|--
  “ (((@Zlength ((Int × Int) × Int)) (sorted_roads)) = m) ”

noncomputable def solver_partial_solve_wit_8_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH2 : (Pre n k roads)) (PreH3 : ((0 : Int) <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1))) (PreH6 : ((0 : Int) <= sum)) (PreH7 : (sum <= (200000 * 1000000000))) (PreH8 : ((0 : Int) <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Int) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH12 : (RoadEncoding sorted_roads sorted_raw)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (DSUState n roads selected parent)) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH16 : (sum ≠ (0 : Int))) (PreH17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full p n parent)
  ** (intArray.undef_seg p n n)
|--
  “ ((0 : Int) <= m) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (sorted_roads)) = m) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ (Pre n k roads) ” &&
  “ ((0 : Int) <= processed) ” &&
  “ (processed <= m) ” &&
  “ (used = (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw order) ” &&
  “ (RoadEncoding sorted_roads sorted_raw) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected parent) ” &&
  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum) ” &&
  “ (sum ≠ (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum) ”
  &&  (EdgeArray.full e m sorted_roads)
  ** (EdgeArray.full input m roads)
  ** (intArray.full p n parent)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_8_pure (programVariables := programVariables) -> solver_partial_solve_wit_8_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_9_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH2 : (Pre n k roads)) (PreH3 : ((0 : Int) <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1))) (PreH6 : ((0 : Int) <= sum)) (PreH7 : (sum <= (200000 * 1000000000))) (PreH8 : ((0 : Int) <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Int) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH12 : (RoadEncoding sorted_roads sorted_raw)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (DSUState n roads selected parent)) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH16 : (sum = (0 : Int))) (PreH17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m sorted_roads)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n parent)
  ** (intArray.undef_seg p n n)
|--
  “ (((@Zlength ((Int × Int) × Int)) (sorted_roads)) = m) ”
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (closest <= 9223372036854775807)) (PreH2 : (sum <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (closest >= (-9223372036854775808))) (PreH5 : (sum >= (-9223372036854775808))) (PreH6 : (k >= (-9223372036854775808))) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH14 : (Pre n k roads)) (PreH15 : ((0 : Int) <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1))) (PreH18 : ((0 : Int) <= sum)) (PreH19 : (sum <= (200000 * 1000000000))) (PreH20 : ((0 : Int) <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Int) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH24 : (RoadEncoding sorted_roads sorted_raw)) (PreH25 : (ClosestRoadPrefix k roads m closest)) (PreH26 : (DSUState n roads selected parent)) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH28 : (sum = (0 : Int))) (PreH29 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m sorted_roads)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n parent)
|--
  “ (((@Zlength ((Int × Int) × Int)) (sorted_roads)) = m) ”
)

noncomputable def solver_partial_solve_wit_9_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (closest <= 9223372036854775807)) (PreH2 : (sum <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (closest >= (-9223372036854775808))) (PreH5 : (sum >= (-9223372036854775808))) (PreH6 : (k >= (-9223372036854775808))) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH14 : (Pre n k roads)) (PreH15 : ((0 : Int) <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1))) (PreH18 : ((0 : Int) <= sum)) (PreH19 : (sum <= (200000 * 1000000000))) (PreH20 : ((0 : Int) <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Int) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH24 : (RoadEncoding sorted_roads sorted_raw)) (PreH25 : (ClosestRoadPrefix k roads m closest)) (PreH26 : (DSUState n roads selected parent)) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH28 : (sum = (0 : Int))) (PreH29 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** (EdgeArray.full e m sorted_roads)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n parent)
|--
  “ (((@Zlength ((Int × Int) × Int)) (sorted_roads)) = m) ”

noncomputable def solver_partial_solve_wit_9_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH2 : (Pre n k roads)) (PreH3 : ((0 : Int) <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1))) (PreH6 : ((0 : Int) <= sum)) (PreH7 : (sum <= (200000 * 1000000000))) (PreH8 : ((0 : Int) <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Int) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH12 : (RoadEncoding sorted_roads sorted_raw)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (DSUState n roads selected parent)) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH16 : (sum = (0 : Int))) (PreH17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest)) ,
  (EdgeArray.full input m roads)
  ** (EdgeArray.full e m sorted_roads)
  ** (intArray.full p n parent)
  ** (intArray.undef_seg p n n)
|--
  “ ((0 : Int) <= m) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (sorted_roads)) = m) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ (Pre n k roads) ” &&
  “ ((0 : Int) <= processed) ” &&
  “ (processed <= m) ” &&
  “ (used = (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw order) ” &&
  “ (RoadEncoding sorted_roads sorted_raw) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected parent) ” &&
  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum) ” &&
  “ (sum = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest) ”
  &&  (EdgeArray.full e m sorted_roads)
  ** (EdgeArray.full input m roads)
  ** (intArray.full p n parent)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_9_pure (programVariables := programVariables) -> solver_partial_solve_wit_9_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_10_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH2 : (Pre n k roads)) (PreH3 : ((0 : Int) <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1))) (PreH6 : ((0 : Int) <= sum)) (PreH7 : (sum <= (200000 * 1000000000))) (PreH8 : ((0 : Int) <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Int) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH12 : (RoadEncoding sorted_roads sorted_raw)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (DSUState n roads selected parent)) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH16 : (sum ≠ (0 : Int))) (PreH17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n parent)
|--
  “ ((0 : Int) <= n) ”
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (closest <= 9223372036854775807)) (PreH2 : (sum <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (closest >= (-9223372036854775808))) (PreH5 : (sum >= (-9223372036854775808))) (PreH6 : (k >= (-9223372036854775808))) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH14 : (Pre n k roads)) (PreH15 : ((0 : Int) <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1))) (PreH18 : ((0 : Int) <= sum)) (PreH19 : (sum <= (200000 * 1000000000))) (PreH20 : ((0 : Int) <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Int) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH24 : (RoadEncoding sorted_roads sorted_raw)) (PreH25 : (ClosestRoadPrefix k roads m closest)) (PreH26 : (DSUState n roads selected parent)) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH28 : (sum ≠ (0 : Int))) (PreH29 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n parent)
|--
  “ ((0 : Int) <= n) ”
)

noncomputable def solver_partial_solve_wit_10_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (closest <= 9223372036854775807)) (PreH2 : (sum <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (closest >= (-9223372036854775808))) (PreH5 : (sum >= (-9223372036854775808))) (PreH6 : (k >= (-9223372036854775808))) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH14 : (Pre n k roads)) (PreH15 : ((0 : Int) <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1))) (PreH18 : ((0 : Int) <= sum)) (PreH19 : (sum <= (200000 * 1000000000))) (PreH20 : ((0 : Int) <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Int) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH24 : (RoadEncoding sorted_roads sorted_raw)) (PreH25 : (ClosestRoadPrefix k roads m closest)) (PreH26 : (DSUState n roads selected parent)) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH28 : (sum ≠ (0 : Int))) (PreH29 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n parent)
|--
  “ ((0 : Int) <= n) ”

noncomputable def solver_partial_solve_wit_10_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (p : Int) ,
forall (PreH1 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH2 : (Pre n k roads)) (PreH3 : ((0 : Int) <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1))) (PreH6 : ((0 : Int) <= sum)) (PreH7 : (sum <= (200000 * 1000000000))) (PreH8 : ((0 : Int) <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Int) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH12 : (RoadEncoding sorted_roads sorted_raw)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (DSUState n roads selected parent)) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH16 : (sum ≠ (0 : Int))) (PreH17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum)) ,
  (EdgeArray.full input m roads)
  ** (intArray.full p n parent)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ (Pre n k roads) ” &&
  “ ((0 : Int) <= processed) ” &&
  “ (processed <= m) ” &&
  “ (used = (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw order) ” &&
  “ (RoadEncoding sorted_roads sorted_raw) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected parent) ” &&
  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum) ” &&
  “ (sum ≠ (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads sum) ”
  &&  (intArray.full p n parent)
  ** (intArray.undef_seg p n n)
  ** (EdgeArray.full input m roads)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_10_pure (programVariables := programVariables) -> solver_partial_solve_wit_10_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_11_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH2 : (Pre n k roads)) (PreH3 : ((0 : Int) <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1))) (PreH6 : ((0 : Int) <= sum)) (PreH7 : (sum <= (200000 * 1000000000))) (PreH8 : ((0 : Int) <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Int) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH12 : (RoadEncoding sorted_roads sorted_raw)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (DSUState n roads selected parent)) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH16 : (sum = (0 : Int))) (PreH17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n parent)
|--
  “ ((0 : Int) <= n) ”
) ∨
(
forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (closest <= 9223372036854775807)) (PreH2 : (sum <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (closest >= (-9223372036854775808))) (PreH5 : (sum >= (-9223372036854775808))) (PreH6 : (k >= (-9223372036854775808))) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH14 : (Pre n k roads)) (PreH15 : ((0 : Int) <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1))) (PreH18 : ((0 : Int) <= sum)) (PreH19 : (sum <= (200000 * 1000000000))) (PreH20 : ((0 : Int) <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Int) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH24 : (RoadEncoding sorted_roads sorted_raw)) (PreH25 : (ClosestRoadPrefix k roads m closest)) (PreH26 : (DSUState n roads selected parent)) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH28 : (sum = (0 : Int))) (PreH29 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n parent)
|--
  “ ((0 : Int) <= n) ”
)

noncomputable def solver_partial_solve_wit_11_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (e : Int) (p : Int) ,
forall (PreH1 : (closest <= 9223372036854775807)) (PreH2 : (sum <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (closest >= (-9223372036854775808))) (PreH5 : (sum >= (-9223372036854775808))) (PreH6 : (k >= (-9223372036854775808))) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH14 : (Pre n k roads)) (PreH15 : ((0 : Int) <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1))) (PreH18 : ((0 : Int) <= sum)) (PreH19 : (sum <= (200000 * 1000000000))) (PreH20 : ((0 : Int) <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Int) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH24 : (RoadEncoding sorted_roads sorted_raw)) (PreH25 : (ClosestRoadPrefix k roads m closest)) (PreH26 : (DSUState n roads selected parent)) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH28 : (sum = (0 : Int))) (PreH29 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** ((( &( "closest" ) )) # Int64 |-> (closest))
  ** (EdgeArray.full input m roads)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p n parent)
|--
  “ ((0 : Int) <= n) ”

noncomputable def solver_partial_solve_wit_11_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (roads : (List ((Int × Int) × Int))) (n : Int) (m : Int) (k : Int) (input : Int) (sorted_roads : (List ((Int × Int) × Int))) (sorted_raw : (List Int)) (order : (List Int)) (parent : (List Int)) (selected : (List Int)) (processed : Int) (used : Int) (sum : Int) (closest : Int) (p : Int) ,
forall (PreH1 : (m = ((@Zlength ((Int × Int) × Int)) (roads)))) (PreH2 : (Pre n k roads)) (PreH3 : ((0 : Int) <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1))) (PreH6 : ((0 : Int) <= sum)) (PreH7 : (sum <= (200000 * 1000000000))) (PreH8 : ((0 : Int) <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Int) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order)) (PreH12 : (RoadEncoding sorted_roads sorted_raw)) (PreH13 : (ClosestRoadPrefix k roads m closest)) (PreH14 : (DSUState n roads selected parent)) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum)) (PreH16 : (sum = (0 : Int))) (PreH17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest)) ,
  (EdgeArray.full input m roads)
  ** (intArray.full p n parent)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (roads))) ” &&
  “ (Pre n k roads) ” &&
  “ ((0 : Int) <= processed) ” &&
  “ (processed <= m) ” &&
  “ (used = (n - 1)) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (200000 * 1000000000)) ” &&
  “ ((0 : Int) <= closest) ” &&
  “ (closest <= 1000000000) ” &&
  “ (((@Zlength Int) (parent)) = n) ” &&
  “ (RoadSortResult roads sorted_roads sorted_raw order) ” &&
  “ (RoadEncoding sorted_roads sorted_raw) ” &&
  “ (ClosestRoadPrefix k roads m closest) ” &&
  “ (DSUState n roads selected parent) ” &&
  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum) ” &&
  “ (sum = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.Spec  n k roads closest) ”
  &&  (intArray.full p n parent)
  ** (intArray.undef_seg p n n)
  ** (EdgeArray.full input m roads)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_11_pure (programVariables := programVariables) -> solver_partial_solve_wit_11_aux (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_cmp_edge_safety_wit_1 : cmp_edge_safety_wit_1 (programVariables := programVariables)
  proof_of_cmp_edge_safety_wit_2 : cmp_edge_safety_wit_2 (programVariables := programVariables)
  proof_of_cmp_edge_safety_wit_3 : cmp_edge_safety_wit_3 (programVariables := programVariables)
  proof_of_cmp_edge_safety_wit_4 : cmp_edge_safety_wit_4 (programVariables := programVariables)
  proof_of_find_partial_solve_wit_1 : find_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_find_partial_solve_wit_2 : find_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_find_partial_solve_wit_3 : find_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_find_partial_solve_wit_4 : find_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_find_partial_solve_wit_5 : find_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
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
  proof_of_cmp_edge_entail_wit_1 : cmp_edge_entail_wit_1 (programVariables := programVariables)
  proof_of_cmp_edge_return_wit_1 : cmp_edge_return_wit_1 (programVariables := programVariables)
  proof_of_cmp_edge_return_wit_2 : cmp_edge_return_wit_2 (programVariables := programVariables)
  proof_of_cmp_edge_return_wit_3 : cmp_edge_return_wit_3 (programVariables := programVariables)
  proof_of_find_entail_wit_1 : find_entail_wit_1 (programVariables := programVariables)
  proof_of_find_entail_wit_2 : find_entail_wit_2 (programVariables := programVariables)
  proof_of_find_return_wit_1 : find_return_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_3 : solver_entail_wit_3_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_4 : solver_entail_wit_3_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6_pure : solver_partial_solve_wit_6_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_8_pure : solver_partial_solve_wit_8_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_9_pure : solver_partial_solve_wit_9_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_10_pure : solver_partial_solve_wit_10_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_11_pure : solver_partial_solve_wit_11_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_goal
