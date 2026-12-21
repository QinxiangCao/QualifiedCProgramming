import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_lib
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P029_690D1_the_wall_easy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (((@Zlength (List Int)) (grid_data)) = r)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < r)) -> (((@Zlength Int) ((Znth i grid_data __default))) = c))) (PreH7 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < r)) ∧ ((0 : Int) <= j)) ∧ (j < c)) -> ((((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))) = 66) ∨ (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))) = 46)))) (PreH8 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ( &( "occupied" ) ) 100 ((@repeat_Z Int) ((0 : Int)) (100)))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (cell : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (Pre r c grid_data)) (PreH6 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < r)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j < c)) (PreH12 : (WallColumnsDuringRow grid_data i j occupied_data)) (PreH13 : (cell = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))) (PreH14 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (cell)))) ,
  ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((((grid + (i * (sizeof(CHAR) * 105))) + (j * sizeof(CHAR)))) # Char |-> (cell))
  ** (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 ((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ (66 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 66) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (cell : Int) (i : Int) (j : Int) ,
forall (PreH1 : (cell = 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) (PreH14 : (cell = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))) (PreH15 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (cell)))) ,
  ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((((grid + (i * (sizeof(CHAR) * 105))) + (j * sizeof(CHAR)))) # Char |-> (cell))
  ** (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 ((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (Pre r c grid_data)) (PreH6 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < r)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j < c)) (PreH12 : (WallColumnsDuringRow grid_data i (j + 1) occupied_data)) ,
  ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (Pre r c grid_data)) (PreH6 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < r)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j < c)) (PreH12 : (WallColumnsDuringRow grid_data i (j + 1) occupied_data)) ,
  ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data)) ,
  ((( &( "segments" ) )) # Int |->_)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "segments" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < c)) (PreH3 : (1 <= r)) (PreH4 : (r <= 100)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (Pre r c grid_data)) (PreH8 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= c)) (PreH12 : ((0 : Int) <= segments)) (PreH13 : (segments <= j)) (PreH14 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH15 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data)) (PreH9 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : ((0 : Int) <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH16 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data)) (PreH9 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : ((0 : Int) <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH16 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth (j - 1) occupied_data (0 : Int)) = (0 : Int))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data)) (PreH10 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= c)) (PreH14 : ((0 : Int) <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH17 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ ((segments + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (segments + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth (j - 1) occupied_data (0 : Int)) = (0 : Int))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data)) (PreH10 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= c)) (PreH14 : ((0 : Int) <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH17 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data)) (PreH9 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : ((0 : Int) <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH16 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ ((segments + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (segments + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data)) (PreH9 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : ((0 : Int) <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH16 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth (j - 1) occupied_data (0 : Int)) = (0 : Int))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data)) (PreH10 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= c)) (PreH14 : ((0 : Int) <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH17 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> ((segments + 1)))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth (j - 1) occupied_data (0 : Int)) = (0 : Int))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data)) (PreH10 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= c)) (PreH14 : ((0 : Int) <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH17 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> ((segments + 1)))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data)) (PreH9 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : ((0 : Int) <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH16 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> ((segments + 1)))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data)) (PreH9 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : ((0 : Int) <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH16 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> ((segments + 1)))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth j occupied_data (0 : Int)) = (0 : Int))) (PreH2 : (j < c)) (PreH3 : (1 <= r)) (PreH4 : (r <= 100)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (Pre r c grid_data)) (PreH8 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= c)) (PreH12 : ((0 : Int) <= segments)) (PreH13 : (segments <= j)) (PreH14 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH15 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth j occupied_data (0 : Int)) = (0 : Int))) (PreH2 : (j < c)) (PreH3 : (1 <= r)) (PreH4 : (r <= 100)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (Pre r c grid_data)) (PreH8 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= c)) (PreH12 : ((0 : Int) <= segments)) (PreH13 : (segments <= j)) (PreH14 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH15 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth (j - 1) occupied_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data)) (PreH10 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= c)) (PreH14 : ((0 : Int) <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH17 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth (j - 1) occupied_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data)) (PreH10 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= c)) (PreH14 : ((0 : Int) <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH17 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (((@Zlength (List Int)) (grid_data)) = r)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < r)) -> (((@Zlength Int) ((Znth i grid_data __default))) = c))) (PreH7 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < r)) ∧ ((0 : Int) <= j)) ∧ (j < c)) -> ((((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))) = 66) ∨ (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))) = 46)))) (PreH8 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (intArray.full ( &( "occupied" ) ) 100 ((@repeat_Z Int) ((0 : Int)) (100)))
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  EX occupied_data : (List Int),
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (WallColumnsAfterRows grid_data (0 : Int) occupied_data) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
) ∨
(
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (((@Zlength (List Int)) (grid_data)) = r)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < r)) -> (((@Zlength Int) ((Znth i grid_data __default))) = c))) (PreH7 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < r)) ∧ ((0 : Int) <= j)) ∧ (j < c)) -> ((((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))) = 66) ∨ (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))) = 46)))) (PreH8 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  TT && emp 
|--
  “ (WallColumnsAfterRows grid_data (0 : Int) ((@repeat_Z Int) ((0 : Int)) (100))) ” &&
  “ (Pre r c grid_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (((@Zlength (List Int)) (grid_data)) = r)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < r)) -> (((@Zlength Int) ((Znth i grid_data __default))) = c))) (PreH7 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < r)) ∧ ((0 : Int) <= j)) ∧ (j < c)) -> ((((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))) = 66) ∨ (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))) = 46)))) (PreH8 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (WallColumnsAfterRows grid_data (0 : Int) ((@repeat_Z Int) ((0 : Int)) (100)))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (((@Zlength (List Int)) (grid_data)) = r)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < r)) -> (((@Zlength Int) ((Znth i grid_data __default))) = c))) (PreH7 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < r)) ∧ ((0 : Int) <= j)) ∧ (j < c)) -> ((((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))) = 66) ∨ (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))) = 46)))) (PreH8 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (Pre r c grid_data)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data)) ,
  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  EX occupied_data_2 : (List Int),
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (WallColumnsDuringRow grid_data i (0 : Int) occupied_data_2) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data_2)
) ∨
(
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data)) ,
  TT && emp 
|--
  “ (WallColumnsDuringRow grid_data i (0 : Int) occupied_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data)) ,
  (WallColumnsDuringRow grid_data i (0 : Int) occupied_data)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))))) (PreH6 : (j < c)) (PreH7 : (1 <= r)) (PreH8 : (r <= 100)) (PreH9 : (1 <= c)) (PreH10 : (c <= 100)) (PreH11 : (Pre r c grid_data)) (PreH12 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < r)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= c)) (PreH18 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  (charArray2.mixed_full grid r 105 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)))
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  EX occupied_data_2 : (List Int), EX cell : Int,
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < c) ” &&
  “ (WallColumnsDuringRow grid_data i j occupied_data_2) ” &&
  “ (cell = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (cell))) ”
  &&  ((((grid + (i * (sizeof(CHAR) * 105))) + (j * sizeof(CHAR)))) # Char |-> (cell))
  ** (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 ((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data_2)
) ∨
(
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))))) (PreH6 : (j < c)) (PreH7 : (1 <= r)) (PreH8 : (r <= 100)) (PreH9 : (1 <= c)) (PreH10 : (c <= 100)) (PreH11 : (Pre r c grid_data)) (PreH12 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < r)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= c)) (PreH18 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 (Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)) __default))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)))
|--
  “ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)) __default)) (j))))) ” &&
  “ (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)) __default)) (j)) = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)) __default) j) ”
  &&  (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 ((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 grid_mem)
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))))) (PreH6 : (j < c)) (PreH7 : (1 <= r)) (PreH8 : (r <= 100)) (PreH9 : (1 <= c)) (PreH10 : (c <= 100)) (PreH11 : (Pre r c grid_data)) (PreH12 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < r)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= c)) (PreH18 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 (Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)) __default))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)))
|--
  “ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)) __default)) (j))))) ”

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))))) (PreH6 : (j < c)) (PreH7 : (1 <= r)) (PreH8 : (r <= 100)) (PreH9 : (1 <= c)) (PreH10 : (c <= 100)) (PreH11 : (Pre r c grid_data)) (PreH12 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < r)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= c)) (PreH18 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 (Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)) __default))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)))
|--
  “ (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)) __default)) (j)) = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int)))) ”

noncomputable def solver_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))))) (PreH6 : (j < c)) (PreH7 : (1 <= r)) (PreH8 : (r <= 100)) (PreH9 : (1 <= c)) (PreH10 : (c <= 100)) (PreH11 : (Pre r c grid_data)) (PreH12 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < r)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= c)) (PreH18 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 (Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)) __default))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)) __default) j) ”

noncomputable def solver_entail_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))))) (PreH6 : (j < c)) (PreH7 : (1 <= r)) (PreH8 : (r <= 100)) (PreH9 : (1 <= c)) (PreH10 : (c <= 100)) (PreH11 : (Pre r c grid_data)) (PreH12 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < r)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= c)) (PreH18 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 (Znth i ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)) __default))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)))
|--
  (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 ((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 grid_mem)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (cell : Int) (i : Int) (j : Int) ,
forall (PreH1 : (cell = 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) (PreH14 : (cell = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))) (PreH15 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (cell)))) ,
  (intArray.full ( &( "occupied" ) ) 100 ((@replace_Znth Int) (j) (1) (occupied_data)))
  ** (charArray2.mixed_full grid r 105 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)))
|--
  EX occupied_data_2 : (List Int),
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < c) ” &&
  “ (WallColumnsDuringRow grid_data i (j + 1) occupied_data_2) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data_2)
) ∨
(
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (cell : Int) (i : Int) (j : Int) ,
forall (PreH1 : (cell = 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) (PreH14 : (cell = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))) (PreH15 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (cell)))) ,
  (charArray2.mixed_full grid r 105 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)))
|--
  “ (WallColumnsDuringRow grid_data i (j + 1) ((@replace_Znth Int) (j) (1) (occupied_data))) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (cell : Int) (i : Int) (j : Int) ,
forall (PreH1 : (cell = 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) (PreH14 : (cell = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))) (PreH15 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (cell)))) ,
  (charArray2.mixed_full grid r 105 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)))
|--
  “ (WallColumnsDuringRow grid_data i (j + 1) ((@replace_Znth Int) (j) (1) (occupied_data))) ”

noncomputable def solver_entail_wit_4_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (cell : Int) (i : Int) (j : Int) ,
forall (PreH1 : (cell = 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) (PreH14 : (cell = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))) (PreH15 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (cell)))) ,
  (charArray2.mixed_full grid r 105 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) (grid_mem)))
|--
  (charArray2.mixed_full grid r 105 grid_mem)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (cell : Int) (i : Int) (j : Int) ,
forall (PreH1 : (cell ≠ 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) (PreH14 : (cell = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))) (PreH15 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (cell)))) ,
  ((((grid + (i * (sizeof(CHAR) * 105))) + (j * sizeof(CHAR)))) # Char |-> (cell))
  ** (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 ((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  EX occupied_data_2 : (List Int),
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < c) ” &&
  “ (WallColumnsDuringRow grid_data i (j + 1) occupied_data_2) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data_2)
) ∨
(
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (cell : Int) (i : Int) (j : Int) ,
forall (PreH1 : (cell ≠ 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) (PreH14 : (cell = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))) (PreH15 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (cell)))) ,
  ((((grid + (i * (sizeof(CHAR) * 105))) + (j * sizeof(CHAR)))) # Char |-> (cell))
  ** (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 ((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 grid_mem)
|--
  “ (WallColumnsDuringRow grid_data i (j + 1) occupied_data) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (cell : Int) (i : Int) (j : Int) ,
forall (PreH1 : (cell ≠ 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) (PreH14 : (cell = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))) (PreH15 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (cell)))) ,
  ((((grid + (i * (sizeof(CHAR) * 105))) + (j * sizeof(CHAR)))) # Char |-> (cell))
  ** (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 ((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 grid_mem)
|--
  “ (WallColumnsDuringRow grid_data i (j + 1) occupied_data) ”

noncomputable def solver_entail_wit_4_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (cell : Int) (i : Int) (j : Int) ,
forall (PreH1 : (cell ≠ 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) (PreH14 : (cell = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))) (PreH15 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (cell)))) ,
  ((((grid + (i * (sizeof(CHAR) * 105))) + (j * sizeof(CHAR)))) # Char |-> (cell))
  ** (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 ((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 grid_mem)
|--
  (charArray2.mixed_full grid r 105 grid_mem)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  EX occupied_data_2 : (List Int),
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (WallColumnsAfterRows grid_data (i + 1) occupied_data_2) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data_2)
) ∨
(
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  TT && emp 
|--
  “ (WallColumnsAfterRows grid_data (i + 1) occupied_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  (WallColumnsAfterRows grid_data (i + 1) occupied_data)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (Pre r c grid_data)) (PreH6 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < r)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j < c)) (PreH12 : (WallColumnsDuringRow grid_data i (j + 1) occupied_data)) ,
  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  EX occupied_data_2 : (List Int),
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= c) ” &&
  “ (WallColumnsDuringRow grid_data i (j + 1) occupied_data_2) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data_2)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data)) ,
  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  EX occupied_data_2 : (List Int),
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= c) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (WallColumnsAfterRows grid_data r occupied_data_2) ” &&
  “ (SegmentCountPrefix grid_data (0 : Int) (0 : Int)) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data_2)
) ∨
(
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data)) ,
  TT && emp 
|--
  “ (SegmentCountPrefix grid_data (0 : Int) (0 : Int)) ” &&
  “ (WallColumnsAfterRows grid_data r occupied_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data)) ,
  (SegmentCountPrefix grid_data (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data)) ,
  (WallColumnsAfterRows grid_data r occupied_data)

noncomputable def solver_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth (j - 1) occupied_data (0 : Int)) = (0 : Int))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data)) (PreH10 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= c)) (PreH14 : ((0 : Int) <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH17 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  EX occupied_data_2 : (List Int),
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= c) ” &&
  “ ((0 : Int) <= (segments + 1)) ” &&
  “ ((segments + 1) <= (j + 1)) ” &&
  “ (WallColumnsAfterRows grid_data r occupied_data_2) ” &&
  “ (SegmentCountPrefix grid_data (j + 1) (segments + 1)) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data_2)
) ∨
(
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth (j - 1) occupied_data (0 : Int)) = (0 : Int))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data)) (PreH10 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= c)) (PreH14 : ((0 : Int) <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH17 : (SegmentCountPrefix grid_data j segments)) ,
  TT && emp 
|--
  “ (SegmentCountPrefix grid_data (j + 1) (segments + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth (j - 1) occupied_data (0 : Int)) = (0 : Int))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data)) (PreH10 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= c)) (PreH14 : ((0 : Int) <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH17 : (SegmentCountPrefix grid_data j segments)) ,
  (SegmentCountPrefix grid_data (j + 1) (segments + 1))

noncomputable def solver_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data)) (PreH9 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : ((0 : Int) <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH16 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  EX occupied_data_2 : (List Int),
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= c) ” &&
  “ ((0 : Int) <= (segments + 1)) ” &&
  “ ((segments + 1) <= (j + 1)) ” &&
  “ (WallColumnsAfterRows grid_data r occupied_data_2) ” &&
  “ (SegmentCountPrefix grid_data (j + 1) (segments + 1)) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data_2)
) ∨
(
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data)) (PreH9 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : ((0 : Int) <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH16 : (SegmentCountPrefix grid_data j segments)) ,
  TT && emp 
|--
  “ (SegmentCountPrefix grid_data ((0 : Int) + 1) (segments + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data)) (PreH9 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : ((0 : Int) <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH16 : (SegmentCountPrefix grid_data j segments)) ,
  (SegmentCountPrefix grid_data ((0 : Int) + 1) (segments + 1))

noncomputable def solver_entail_wit_8_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth j occupied_data (0 : Int)) = (0 : Int))) (PreH2 : (j < c)) (PreH3 : (1 <= r)) (PreH4 : (r <= 100)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (Pre r c grid_data)) (PreH8 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= c)) (PreH12 : ((0 : Int) <= segments)) (PreH13 : (segments <= j)) (PreH14 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH15 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  EX occupied_data_2 : (List Int),
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= c) ” &&
  “ ((0 : Int) <= segments) ” &&
  “ (segments <= (j + 1)) ” &&
  “ (WallColumnsAfterRows grid_data r occupied_data_2) ” &&
  “ (SegmentCountPrefix grid_data (j + 1) segments) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data_2)
) ∨
(
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth j occupied_data (0 : Int)) = (0 : Int))) (PreH2 : (j < c)) (PreH3 : (1 <= r)) (PreH4 : (r <= 100)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (Pre r c grid_data)) (PreH8 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= c)) (PreH12 : ((0 : Int) <= segments)) (PreH13 : (segments <= j)) (PreH14 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH15 : (SegmentCountPrefix grid_data j segments)) ,
  TT && emp 
|--
  “ (SegmentCountPrefix grid_data (j + 1) segments) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth j occupied_data (0 : Int)) = (0 : Int))) (PreH2 : (j < c)) (PreH3 : (1 <= r)) (PreH4 : (r <= 100)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (Pre r c grid_data)) (PreH8 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= c)) (PreH12 : ((0 : Int) <= segments)) (PreH13 : (segments <= j)) (PreH14 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH15 : (SegmentCountPrefix grid_data j segments)) ,
  (SegmentCountPrefix grid_data (j + 1) segments)

noncomputable def solver_entail_wit_8_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth (j - 1) occupied_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data)) (PreH10 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= c)) (PreH14 : ((0 : Int) <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH17 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  EX occupied_data_2 : (List Int),
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= c) ” &&
  “ ((0 : Int) <= segments) ” &&
  “ (segments <= (j + 1)) ” &&
  “ (WallColumnsAfterRows grid_data r occupied_data_2) ” &&
  “ (SegmentCountPrefix grid_data (j + 1) segments) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data_2)
) ∨
(
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth (j - 1) occupied_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data)) (PreH10 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= c)) (PreH14 : ((0 : Int) <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH17 : (SegmentCountPrefix grid_data j segments)) ,
  TT && emp 
|--
  “ (SegmentCountPrefix grid_data (j + 1) segments) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : ((Znth (j - 1) occupied_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data)) (PreH10 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= c)) (PreH14 : ((0 : Int) <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH17 : (SegmentCountPrefix grid_data j segments)) ,
  (SegmentCountPrefix grid_data (j + 1) segments)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= c)) (PreH11 : ((0 : Int) <= segments)) (PreH12 : (segments <= j)) (PreH13 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH14 : (SegmentCountPrefix grid_data j segments)) ,
  (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_lib.Spec  r c grid_data segments) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
) ∨
(
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= c)) (PreH11 : ((0 : Int) <= segments)) (PreH12 : (segments <= j)) (PreH13 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH14 : (SegmentCountPrefix grid_data j segments)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_lib.Spec  r c grid_data segments) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= c)) (PreH11 : ((0 : Int) <= segments)) (PreH12 : (segments <= j)) (PreH13 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH14 : (SegmentCountPrefix grid_data j segments)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_lib.Spec  r c grid_data segments)

noncomputable def solver_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int)))))) ”
) ∨
(
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (r <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (c >= INT_MIN)) (PreH8 : (r >= INT_MIN)) (PreH9 : (j < c)) (PreH10 : (1 <= r)) (PreH11 : (r <= 100)) (PreH12 : (1 <= c)) (PreH13 : (c <= 100)) (PreH14 : (Pre r c grid_data)) (PreH15 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH16 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < r)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= c)) (PreH21 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int)))))) ”
)

noncomputable def solver_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (r <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (c >= INT_MIN)) (PreH8 : (r >= INT_MIN)) (PreH9 : (j < c)) (PreH10 : (1 <= r)) (PreH11 : (r <= 100)) (PreH12 : (1 <= c)) (PreH13 : (c <= 100)) (PreH14 : (Pre r c grid_data)) (PreH15 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH16 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < r)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= c)) (PreH21 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int)))))) ”

noncomputable def solver_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) ,
  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < c) ” &&
  “ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int)))))) ” &&
  “ (j < c) ” &&
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= c) ” &&
  “ (WallColumnsDuringRow grid_data i j occupied_data) ”
  &&  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_1_pure (programVariables := programVariables) -> solver_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (cell : Int) (i : Int) (j : Int) ,
forall (PreH1 : (cell = 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < r)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data)) (PreH14 : (cell = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))) (PreH15 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (cell)))) ,
  ((((grid + (i * (sizeof(CHAR) * 105))) + (j * sizeof(CHAR)))) # Char |-> (cell))
  ** (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 ((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ (cell = 66) ” &&
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < c) ” &&
  “ (WallColumnsDuringRow grid_data i j occupied_data) ” &&
  “ (cell = ((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (cell))) ”
  &&  (((( &( "occupied" ) ) + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "occupied" ) ) j (0 : Int) 100 occupied_data)
  ** ((((grid + (i * (sizeof(CHAR) * 105))) + (j * sizeof(CHAR)))) # Char |-> (cell))
  ** (charArray.mixed_missing_i (grid + (i * (sizeof(CHAR) * 105))) j (0 : Int) 105 ((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 grid_mem)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : (j < c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data)) (PreH7 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= c)) (PreH11 : ((0 : Int) <= segments)) (PreH12 : (segments <= j)) (PreH13 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH14 : (SegmentCountPrefix grid_data j segments)) ,
  (charArray2.mixed_full grid r 105 grid_mem)
  ** (intArray.full ( &( "occupied" ) ) 100 occupied_data)
|--
  “ (j < c) ” &&
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= c) ” &&
  “ ((0 : Int) <= segments) ” &&
  “ (segments <= j) ” &&
  “ (WallColumnsAfterRows grid_data r occupied_data) ” &&
  “ (SegmentCountPrefix grid_data j segments) ”
  &&  (((( &( "occupied" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j occupied_data (0 : Int))))
  ** (intArray.missing_i ( &( "occupied" ) ) j (0 : Int) 100 occupied_data)
  ** (charArray2.mixed_full grid r 105 grid_mem)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (occupied_data : (List Int)) (j : Int) (segments : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : ((Znth j occupied_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data)) (PreH9 : (((@Zlength (List (Option Int))) (grid_mem)) = r)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= c)) (PreH13 : ((0 : Int) <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data)) (PreH16 : (SegmentCountPrefix grid_data j segments)) ,
  (intArray.full ( &( "occupied" ) ) 100 occupied_data)
  ** (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ (j ≠ (0 : Int)) ” &&
  “ ((Znth j occupied_data (0 : Int)) ≠ (0 : Int)) ” &&
  “ (j < c) ” &&
  “ (1 <= r) ” &&
  “ (r <= 100) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (Pre r c grid_data) ” &&
  “ (((@Zlength (List (Option Int))) (grid_mem)) = r) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < r)) -> (((((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int)))))) = 105) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < c)) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (grid_data) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (c) (((@Znth (List (Option Int))) (row) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= c) ” &&
  “ ((0 : Int) <= segments) ” &&
  “ (segments <= j) ” &&
  “ (WallColumnsAfterRows grid_data r occupied_data) ” &&
  “ (SegmentCountPrefix grid_data j segments) ”
  &&  (((( &( "occupied" ) ) + ((j - 1) * sizeof(INT)))) # Int |-> ((Znth (j - 1) occupied_data (0 : Int))))
  ** (intArray.missing_i ( &( "occupied" ) ) (j - 1) (0 : Int) 100 occupied_data)
  ** (charArray2.mixed_full grid r 105 grid_mem)

noncomputable def solver_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))))) ,
  (charArray2.mixed_full grid r 105 grid_mem)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < c) ” &&
  “ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int)))))) ”
  &&  (charArray.mixed_full (grid + (i * (sizeof(CHAR) * 105))) 105 ((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 grid_mem)
) ∨
(
forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))))) ,
  (charArray2.mixed_full grid r 105 grid_mem)
|--
  (charArray.mixed_full (grid + (i * (sizeof(CHAR) * 105))) 105 ((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 grid_mem)
)

noncomputable def solver_which_implies_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grid_data : (List (List Int))) (grid_mem : (List (List (Option Int)))) (grid : Int) (r : Int) (c : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (grid_data) ((@List.nil Int)))) ((0 : Int))))))) ,
  (charArray2.mixed_full grid r 105 grid_mem)
|--
  (charArray.mixed_full (grid + (i * (sizeof(CHAR) * 105))) 105 ((@Znth (List (Option Int))) (i) (grid_mem) ((@List.nil (Option Int)))))
  ** (charArray2.mixed_missing_i grid i (0 : Int) r 105 grid_mem)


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
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_3 : solver_entail_wit_8_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_4 : solver_entail_wit_8_4 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_goal
