import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P057_1355C_count_triangles_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= B)) (PreH3 : (B <= C)) (PreH4 : (C <= D)) (PreH5 : (D <= 500000)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= B)) (PreH3 : (B <= C)) (PreH4 : (C <= D)) (PreH5 : (D <= 500000)) ,
  ((( &( "s" ) )) # Int64 |->_)
  ** ((( &( "total" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
|--
  “ ((A + B) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (A + B)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= B)) (PreH3 : (B <= C)) (PreH4 : (C <= D)) (PreH5 : (D <= 500000)) (PreH6 : ((A + B) <= s)) (PreH7 : (s <= ((B + C) + 1))) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= ((s - (A + B)) * 250000000000))) (PreH10 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((B + C) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (B + C)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (s <= (B + C))) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= ((B + C) + 1))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (TrianglePrefix A B C D s total)) ,
  ((( &( "xlo" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((s - C) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s - C)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (A <= (s - C))) (PreH2 : (s <= (B + C))) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B) <= s)) (PreH9 : (s <= ((B + C) + 1))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= ((s - (A + B)) * 250000000000))) (PreH12 : (TrianglePrefix A B C D s total)) ,
  ((( &( "xlo" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((s - C) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s - C)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (A > (s - C))) (PreH2 : (s <= (B + C))) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B) <= s)) (PreH9 : (s <= ((B + C) + 1))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= ((s - (A + B)) * 250000000000))) (PreH12 : (TrianglePrefix A B C D s total)) ,
  ((( &( "xhi" ) )) # Int64 |->_)
  ** ((( &( "xlo" ) )) # Int64 |-> (A))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((s - B) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s - B)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B >= (s - B))) (PreH2 : (A > (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  ((( &( "xhi" ) )) # Int64 |->_)
  ** ((( &( "xlo" ) )) # Int64 |-> (A))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((s - B) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s - B)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (A <= (s - C))) (PreH2 : (s <= (B + C))) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B) <= s)) (PreH9 : (s <= ((B + C) + 1))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= ((s - (A + B)) * 250000000000))) (PreH12 : (TrianglePrefix A B C D s total)) ,
  ((( &( "xhi" ) )) # Int64 |->_)
  ** ((( &( "xlo" ) )) # Int64 |-> ((s - C)))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((s - B) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s - B)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B >= (s - B))) (PreH2 : (A <= (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  ((( &( "xhi" ) )) # Int64 |->_)
  ** ((( &( "xlo" ) )) # Int64 |-> ((s - C)))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((s - B) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s - B)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (xlo > xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
|--
  “ False ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total)) ,
  ((( &( "pairs" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
|--
  “ (((xhi - xlo) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((xhi - xlo) + 1)) ”
) ∨
(
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total)) ,
  ((( &( "pairs" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
|--
  “ (((xhi - xlo) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((xhi - xlo) + 1)) ”
)

noncomputable def solver_safety_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total)) ,
  ((( &( "pairs" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
|--
  “ (((xhi - xlo) + 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total)) ,
  ((( &( "pairs" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
|--
  “ ((-9223372036854775808) <= ((xhi - xlo) + 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total)) ,
  ((( &( "pairs" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
|--
  “ ((xhi - xlo) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (xhi - xlo)) ”
) ∨
(
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total)) ,
  ((( &( "pairs" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
|--
  “ ((xhi - xlo) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (xhi - xlo)) ”
)

noncomputable def solver_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total)) ,
  ((( &( "pairs" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
|--
  “ ((xhi - xlo) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total)) ,
  ((( &( "pairs" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
|--
  “ ((-9223372036854775808) <= (xhi - xlo)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total)) ,
  ((( &( "pairs" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total)) ,
  ((( &( "zhi" ) )) # Int64 |->_)
  ** ((( &( "pairs" ) )) # Int64 |-> (((xhi - xlo) + 1)))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
|--
  “ ((s - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s - 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total)) ,
  ((( &( "zhi" ) )) # Int64 |->_)
  ** ((( &( "pairs" ) )) # Int64 |-> (((xhi - xlo) + 1)))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (D >= (s - 1))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B) <= s)) (PreH9 : (s <= (B + C))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= ((s - (A + B)) * 250000000000))) (PreH12 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH13 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total)) ,
  ((( &( "zhi" ) )) # Int64 |->_)
  ** ((( &( "pairs" ) )) # Int64 |-> (((xhi - xlo) + 1)))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
|--
  “ ((s - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s - 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (D >= (s - 1))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B) <= s)) (PreH9 : (s <= (B + C))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= ((s - (A + B)) * 250000000000))) (PreH12 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH13 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total)) ,
  ((( &( "zhi" ) )) # Int64 |->_)
  ** ((( &( "pairs" ) )) # Int64 |-> (((xhi - xlo) + 1)))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
  ** ((( &( "pairs" ) )) # Int64 |-> (pairs))
  ** ((( &( "zhi" ) )) # Int64 |-> (zhi))
|--
  “ ((total + (pairs * ((zhi - C) + 1))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (pairs * ((zhi - C) + 1)))) ”
) ∨
(
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
  ** ((( &( "pairs" ) )) # Int64 |-> (pairs))
  ** ((( &( "zhi" ) )) # Int64 |-> (zhi))
|--
  “ ((total + (pairs * ((zhi - C) + 1))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (pairs * ((zhi - C) + 1)))) ”
)

noncomputable def solver_safety_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
  ** ((( &( "pairs" ) )) # Int64 |-> (pairs))
  ** ((( &( "zhi" ) )) # Int64 |-> (zhi))
|--
  “ ((total + (pairs * ((zhi - C) + 1))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
  ** ((( &( "pairs" ) )) # Int64 |-> (pairs))
  ** ((( &( "zhi" ) )) # Int64 |-> (zhi))
|--
  “ ((-9223372036854775808) <= (total + (pairs * ((zhi - C) + 1)))) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
  ** ((( &( "pairs" ) )) # Int64 |-> (pairs))
  ** ((( &( "zhi" ) )) # Int64 |-> (zhi))
|--
  “ ((pairs * ((zhi - C) + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (pairs * ((zhi - C) + 1))) ”
) ∨
(
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
  ** ((( &( "pairs" ) )) # Int64 |-> (pairs))
  ** ((( &( "zhi" ) )) # Int64 |-> (zhi))
|--
  “ ((pairs * ((zhi - C) + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (pairs * ((zhi - C) + 1))) ”
)

noncomputable def solver_safety_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
  ** ((( &( "pairs" ) )) # Int64 |-> (pairs))
  ** ((( &( "zhi" ) )) # Int64 |-> (zhi))
|--
  “ ((pairs * ((zhi - C) + 1)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_19_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
  ** ((( &( "pairs" ) )) # Int64 |-> (pairs))
  ** ((( &( "zhi" ) )) # Int64 |-> (zhi))
|--
  “ ((-9223372036854775808) <= (pairs * ((zhi - C) + 1))) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
  ** ((( &( "pairs" ) )) # Int64 |-> (pairs))
  ** ((( &( "zhi" ) )) # Int64 |-> (zhi))
|--
  “ (((zhi - C) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((zhi - C) + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
  ** ((( &( "pairs" ) )) # Int64 |-> (pairs))
  ** ((( &( "zhi" ) )) # Int64 |-> (zhi))
|--
  “ ((zhi - C) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (zhi - C)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "xlo" ) )) # Int64 |-> (xlo))
  ** ((( &( "xhi" ) )) # Int64 |-> (xhi))
  ** ((( &( "pairs" ) )) # Int64 |-> (pairs))
  ** ((( &( "zhi" ) )) # Int64 |-> (zhi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (pairs * ((zhi - C) + 1)))))
|--
  “ ((s + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s + 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (pairs * ((zhi - C) + 1)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi < C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((s + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s + 1)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi < C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "C" ) )) # Int64 |-> (C))
  ** ((( &( "D" ) )) # Int64 |-> (D))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (C : Int) (D : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= B)) (PreH3 : (B <= C)) (PreH4 : (C <= D)) (PreH5 : (D <= 500000)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= B) ” &&
  “ (B <= C) ” &&
  “ (C <= D) ” &&
  “ (D <= 500000) ” &&
  “ ((A + B) <= (A + B)) ” &&
  “ ((A + B) <= ((B + C) + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (((A + B) - (A + B)) * 250000000000)) ” &&
  “ (TrianglePrefix A B C D (A + B) (0 : Int)) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (C : Int) (D : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= B)) (PreH3 : (B <= C)) (PreH4 : (C <= D)) (PreH5 : (D <= 500000)) ,
  TT && emp 
|--
  “ (TrianglePrefix A B C D (A + B) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= B)) (PreH3 : (B <= C)) (PreH4 : (C <= D)) (PreH5 : (D <= 500000)) ,
  (TrianglePrefix A B C D (A + B) (0 : Int))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B < (s - B))) (PreH2 : (A > (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= B) ” &&
  “ (B <= C) ” &&
  “ (C <= D) ” &&
  “ (D <= 500000) ” &&
  “ ((A + B) <= s) ” &&
  “ (s <= (B + C)) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= ((s - (A + B)) * 250000000000)) ” &&
  “ (A = ((max (α := Int)) (A) ((s - C)))) ” &&
  “ (B = ((min (α := Int)) (B) ((s - B)))) ” &&
  “ (A <= B) ” &&
  “ (TrianglePrefix A B C D s total) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B < (s - B))) (PreH2 : (A > (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ (B = ((min (α := Int)) (B) ((s - B)))) ” &&
  “ (A = ((max (α := Int)) (A) ((s - C)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B < (s - B))) (PreH2 : (A > (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  (B = ((min (α := Int)) (B) ((s - B))))

noncomputable def solver_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B < (s - B))) (PreH2 : (A > (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  (A = ((max (α := Int)) (A) ((s - C))))

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B >= (s - B))) (PreH2 : (A > (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= B) ” &&
  “ (B <= C) ” &&
  “ (C <= D) ” &&
  “ (D <= 500000) ” &&
  “ ((A + B) <= s) ” &&
  “ (s <= (B + C)) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= ((s - (A + B)) * 250000000000)) ” &&
  “ (A = ((max (α := Int)) (A) ((s - C)))) ” &&
  “ ((s - B) = ((min (α := Int)) (B) ((s - B)))) ” &&
  “ (A <= (s - B)) ” &&
  “ (TrianglePrefix A B C D s total) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B >= (s - B))) (PreH2 : (A > (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ ((s - B) = ((min (α := Int)) (B) ((s - B)))) ” &&
  “ (A = ((max (α := Int)) (A) ((s - C)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B >= (s - B))) (PreH2 : (A > (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  ((s - B) = ((min (α := Int)) (B) ((s - B))))

noncomputable def solver_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B >= (s - B))) (PreH2 : (A > (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  (A = ((max (α := Int)) (A) ((s - C))))

noncomputable def solver_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B < (s - B))) (PreH2 : (A <= (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= B) ” &&
  “ (B <= C) ” &&
  “ (C <= D) ” &&
  “ (D <= 500000) ” &&
  “ ((A + B) <= s) ” &&
  “ (s <= (B + C)) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= ((s - (A + B)) * 250000000000)) ” &&
  “ ((s - C) = ((max (α := Int)) (A) ((s - C)))) ” &&
  “ (B = ((min (α := Int)) (B) ((s - B)))) ” &&
  “ ((s - C) <= B) ” &&
  “ (TrianglePrefix A B C D s total) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B < (s - B))) (PreH2 : (A <= (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ (B = ((min (α := Int)) (B) ((s - B)))) ” &&
  “ ((s - C) = ((max (α := Int)) (A) ((s - C)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B < (s - B))) (PreH2 : (A <= (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  (B = ((min (α := Int)) (B) ((s - B))))

noncomputable def solver_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B < (s - B))) (PreH2 : (A <= (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  ((s - C) = ((max (α := Int)) (A) ((s - C))))

noncomputable def solver_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B >= (s - B))) (PreH2 : (A <= (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= B) ” &&
  “ (B <= C) ” &&
  “ (C <= D) ” &&
  “ (D <= 500000) ” &&
  “ ((A + B) <= s) ” &&
  “ (s <= (B + C)) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= ((s - (A + B)) * 250000000000)) ” &&
  “ ((s - C) = ((max (α := Int)) (A) ((s - C)))) ” &&
  “ ((s - B) = ((min (α := Int)) (B) ((s - B)))) ” &&
  “ ((s - C) <= (s - B)) ” &&
  “ (TrianglePrefix A B C D s total) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B >= (s - B))) (PreH2 : (A <= (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ ((s - B) = ((min (α := Int)) (B) ((s - B)))) ” &&
  “ ((s - C) = ((max (α := Int)) (A) ((s - C)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B >= (s - B))) (PreH2 : (A <= (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  ((s - B) = ((min (α := Int)) (B) ((s - B))))

noncomputable def solver_entail_wit_2_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (B >= (s - B))) (PreH2 : (A <= (s - C))) (PreH3 : (s <= (B + C))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B) <= s)) (PreH10 : (s <= ((B + C) + 1))) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= ((s - (A + B)) * 250000000000))) (PreH13 : (TrianglePrefix A B C D s total)) ,
  ((s - C) = ((max (α := Int)) (A) ((s - C))))

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (D < (s - 1))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B) <= s)) (PreH9 : (s <= (B + C))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= ((s - (A + B)) * 250000000000))) (PreH12 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH13 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= B) ” &&
  “ (B <= C) ” &&
  “ (C <= D) ” &&
  “ (D <= 500000) ” &&
  “ ((A + B) <= s) ” &&
  “ (s <= (B + C)) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= ((s - (A + B)) * 250000000000)) ” &&
  “ (xlo = ((max (α := Int)) (A) ((s - C)))) ” &&
  “ (xhi = ((min (α := Int)) (B) ((s - B)))) ” &&
  “ (xlo <= xhi) ” &&
  “ (((xhi - xlo) + 1) = ((xhi - xlo) + 1)) ” &&
  “ (1 <= ((xhi - xlo) + 1)) ” &&
  “ (((xhi - xlo) + 1) <= 500000) ” &&
  “ (D = ((min (α := Int)) (D) ((s - 1)))) ” &&
  “ (TrianglePrefix A B C D s total) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (D < (s - 1))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B) <= s)) (PreH9 : (s <= (B + C))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= ((s - (A + B)) * 250000000000))) (PreH12 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH13 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ (D = ((min (α := Int)) (D) ((s - 1)))) ” &&
  “ (((xhi - xlo) + 1) <= 500000) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (D < (s - 1))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B) <= s)) (PreH9 : (s <= (B + C))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= ((s - (A + B)) * 250000000000))) (PreH12 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH13 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total)) ,
  (D = ((min (α := Int)) (D) ((s - 1))))

noncomputable def solver_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (D < (s - 1))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B) <= s)) (PreH9 : (s <= (B + C))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= ((s - (A + B)) * 250000000000))) (PreH12 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH13 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total)) ,
  (((xhi - xlo) + 1) <= 500000)

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (D >= (s - 1))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B) <= s)) (PreH9 : (s <= (B + C))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= ((s - (A + B)) * 250000000000))) (PreH12 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH13 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= B) ” &&
  “ (B <= C) ” &&
  “ (C <= D) ” &&
  “ (D <= 500000) ” &&
  “ ((A + B) <= s) ” &&
  “ (s <= (B + C)) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= ((s - (A + B)) * 250000000000)) ” &&
  “ (xlo = ((max (α := Int)) (A) ((s - C)))) ” &&
  “ (xhi = ((min (α := Int)) (B) ((s - B)))) ” &&
  “ (xlo <= xhi) ” &&
  “ (((xhi - xlo) + 1) = ((xhi - xlo) + 1)) ” &&
  “ (1 <= ((xhi - xlo) + 1)) ” &&
  “ (((xhi - xlo) + 1) <= 500000) ” &&
  “ ((s - 1) = ((min (α := Int)) (D) ((s - 1)))) ” &&
  “ (TrianglePrefix A B C D s total) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (D >= (s - 1))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B) <= s)) (PreH9 : (s <= (B + C))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= ((s - (A + B)) * 250000000000))) (PreH12 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH13 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ ((s - 1) = ((min (α := Int)) (D) ((s - 1)))) ” &&
  “ (((xhi - xlo) + 1) <= 500000) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (D >= (s - 1))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B) <= s)) (PreH9 : (s <= (B + C))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= ((s - (A + B)) * 250000000000))) (PreH12 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH13 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total)) ,
  ((s - 1) = ((min (α := Int)) (D) ((s - 1))))

noncomputable def solver_entail_wit_3_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) ,
forall (PreH1 : (D >= (s - 1))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B) <= s)) (PreH9 : (s <= (B + C))) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= ((s - (A + B)) * 250000000000))) (PreH12 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH13 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total)) ,
  (((xhi - xlo) + 1) <= 500000)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= B) ” &&
  “ (B <= C) ” &&
  “ (C <= D) ” &&
  “ (D <= 500000) ” &&
  “ ((A + B) <= (s + 1)) ” &&
  “ ((s + 1) <= ((B + C) + 1)) ” &&
  “ ((0 : Int) <= (total + (pairs * ((zhi - C) + 1)))) ” &&
  “ ((total + (pairs * ((zhi - C) + 1))) <= (((s + 1) - (A + B)) * 250000000000)) ” &&
  “ (TrianglePrefix A B C D (s + 1) (total + (pairs * ((zhi - C) + 1)))) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ (TrianglePrefix A B C D (s + 1) (total + (((xhi - xlo) + 1) * ((zhi - C) + 1)))) ” &&
  “ ((total + (((xhi - xlo) + 1) * ((zhi - C) + 1))) <= (((s + 1) - (A + B)) * 250000000000)) ” &&
  “ ((0 : Int) <= (total + (((xhi - xlo) + 1) * ((zhi - C) + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  (TrianglePrefix A B C D (s + 1) (total + (((xhi - xlo) + 1) * ((zhi - C) + 1))))

noncomputable def solver_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((total + (((xhi - xlo) + 1) * ((zhi - C) + 1))) <= (((s + 1) - (A + B)) * 250000000000))

noncomputable def solver_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  ((0 : Int) <= (total + (((xhi - xlo) + 1) * ((zhi - C) + 1))))

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi < C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ (1 <= A) ” &&
  “ (A <= B) ” &&
  “ (B <= C) ” &&
  “ (C <= D) ” &&
  “ (D <= 500000) ” &&
  “ ((A + B) <= (s + 1)) ” &&
  “ ((s + 1) <= ((B + C) + 1)) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (((s + 1) - (A + B)) * 250000000000)) ” &&
  “ (TrianglePrefix A B C D (s + 1) total) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi < C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ (TrianglePrefix A B C D (s + 1) total) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) (xlo : Int) (xhi : Int) (pairs : Int) (zhi : Int) ,
forall (PreH1 : (zhi < C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= (B + C))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (xlo = ((max (α := Int)) (A) ((s - C))))) (PreH12 : (xhi = ((min (α := Int)) (B) ((s - B))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo) + 1))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = ((min (α := Int)) (D) ((s - 1))))) (PreH18 : (TrianglePrefix A B C D s total)) ,
  (TrianglePrefix A B C D (s + 1) total)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (s > (B + C))) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= ((B + C) + 1))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_lib.Spec  A B C D total) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (s > (B + C))) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= ((B + C) + 1))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (TrianglePrefix A B C D s total)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_lib.Spec  A B C D total) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (C : Int) (D : Int) (s : Int) (total : Int) ,
forall (PreH1 : (s > (B + C))) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B) <= s)) (PreH8 : (s <= ((B + C) + 1))) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= ((s - (A + B)) * 250000000000))) (PreH11 : (TrianglePrefix A B C D s total)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_lib.Spec  A B C D total)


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
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_4 : solver_entail_wit_2_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_goal
