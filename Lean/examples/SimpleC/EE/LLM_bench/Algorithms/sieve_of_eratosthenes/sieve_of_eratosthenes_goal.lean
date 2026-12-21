import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program
import SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance sieve_of_eratosthenes_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def solve_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (initial : (List Int)) (n : Int) (f : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (((@Zlength Int) (initial)) = n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** (intArray.seg f 1 (n + 1) initial)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg f 1 (n + 1) current)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((i - 1)) (1) (current)))
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((i - 1)) (1) (current)))
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.seg f 1 (n + 1) current)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.seg f 1 (n + 1) current)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current)))
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solve_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current)))
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((2 - 1)) (1) (((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current)))))
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solve_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveStage n i current)) ,
  (intArray.seg f 1 (n + 1) current)
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.seg f 1 (n + 1) current)
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * 2)) ”

noncomputable def solve_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.seg f 1 (n + 1) current)
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solve_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg f 1 (n + 1) current)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((j - 1)) ((0 : Int)) (current)))
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + i)) ”

noncomputable def solve_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg f 1 (n + 1) current)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg f 1 (n + 1) current)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) ≠ 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  (intArray.seg f 1 (n + 1) current)
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) ≠ 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  (intArray.seg f 1 (n + 1) current)
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (initial : (List Int)) (n : Int) (f : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (((@Zlength Int) (initial)) = n)) ,
  (intArray.seg f 1 (n + 1) initial)
|--
  EX current : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (SieveInitPrefix n 1 current) ”
  &&  (intArray.seg f 1 (n + 1) current)
) ∨
(
forall (initial : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (((@Zlength Int) (initial)) = n)) ,
  TT && emp 
|--
  “ (SieveInitPrefix n 1 initial) ”
  &&  emp
)

noncomputable def solve_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (initial : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (((@Zlength Int) (initial)) = n)) ,
  (SieveInitPrefix n 1 initial)

noncomputable def solve_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((i - 1)) (1) (current)))
|--
  EX current_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (SieveInitPrefix n (i + 1) current_2) ”
  &&  (intArray.seg f 1 (n + 1) current_2)
) ∨
(
forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  TT && emp 
|--
  “ (SieveInitPrefix n (i + 1) ((@replace_Znth Int) ((i - 1)) (1) (current))) ”
  &&  emp
)

noncomputable def solve_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (SieveInitPrefix n (i + 1) ((@replace_Znth Int) ((i - 1)) (1) (current)))

noncomputable def solve_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((2 - 1)) (1) (((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current)))))
|--
  EX current_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (n + 1)) ” &&
  “ (SieveStage n 2 current_2) ”
  &&  (intArray.seg f 1 (n + 1) current_2)
) ∨
(
forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  TT && emp 
|--
  “ (SieveStage n 2 ((@replace_Znth Int) ((2 - 1)) (1) (((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current))))) ”
  &&  emp
)

noncomputable def solve_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (SieveStage n 2 ((@replace_Znth Int) ((2 - 1)) (1) (((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current)))))

noncomputable def solve_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  EX current_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ ((2 * i) <= (i * 2)) ” &&
  “ ((i * 2) <= (n + i)) ” &&
  “ (SieveMarkState n i (i * 2) current_2) ”
  &&  (intArray.seg f 1 (n + 1) current_2)
) ∨
(
forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  TT && emp 
|--
  “ (SieveMarkState n i (i * 2) current) ”
  &&  emp
)

noncomputable def solve_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  (SieveMarkState n i (i * 2) current)

noncomputable def solve_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (f : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((j - 1)) ((0 : Int)) (current)))
|--
  EX current_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ ((2 * i) <= (j + i)) ” &&
  “ ((j + i) <= (n + i)) ” &&
  “ (SieveMarkState n i (j + i) current_2) ”
  &&  (intArray.seg f 1 (n + 1) current_2)
) ∨
(
forall (n : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  TT && emp 
|--
  “ (SieveMarkState n i (j + i) ((@replace_Znth Int) ((j - 1)) ((0 : Int)) (current))) ”
  &&  emp
)

noncomputable def solve_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  (SieveMarkState n i (j + i) ((@replace_Znth Int) ((j - 1)) ((0 : Int)) (current)))

noncomputable def solve_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (f : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  EX current_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (SieveStage n (i + 1) current_2) ”
  &&  (intArray.seg f 1 (n + 1) current_2)
) ∨
(
forall (n : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  TT && emp 
|--
  “ (SieveStage n (i + 1) current) ”
  &&  emp
)

noncomputable def solve_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  (SieveStage n (i + 1) current)

noncomputable def solve_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) ≠ 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  EX current_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (SieveStage n (i + 1) current_2) ”
  &&  (intArray.seg f 1 (n + 1) current_2)
) ∨
(
forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) ≠ 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  TT && emp 
|--
  “ (SieveStage n (i + 1) current) ”
  &&  emp
)

noncomputable def solve_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) ≠ 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  (SieveStage n (i + 1) current)

noncomputable def solve_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveStage n i current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  EX result : (List Int),
  “ (PrimeIndicatorList n result) ”
  &&  (intArray.seg f 1 (n + 1) result)
) ∨
(
forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveStage n i current)) ,
  TT && emp 
|--
  “ (PrimeIndicatorList n current) ”
  &&  emp
)

noncomputable def solve_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveStage n i current)) ,
  (PrimeIndicatorList n current)

noncomputable def solve_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  “ (i <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (SieveInitPrefix n i current) ”
  &&  (((f + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i f i 1 (n + 1) current)

noncomputable def solve_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  “ (i > n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (SieveInitPrefix n i current) ”
  &&  (((f + (1 * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i f 1 1 (n + 1) current)

noncomputable def solve_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current)))
|--
  “ (i > n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (SieveInitPrefix n i current) ”
  &&  (((f + (2 * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i f 2 1 (n + 1) ((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current)))

noncomputable def solve_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveStage n i current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  “ (i <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (2 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (SieveStage n i current) ”
  &&  (((f + (i * sizeof(INT)))) # Int |-> ((Znth (i - 1) current (0 : Int))))
  ** (intArray.missing_i f i 1 (n + 1) current)

noncomputable def solve_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  “ (j <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ ((2 * i) <= j) ” &&
  “ (j <= (n + i)) ” &&
  “ (SieveMarkState n i j current) ”
  &&  (((f + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i f j 1 (n + 1) current)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solve_safety_wit_1 : solve_safety_wit_1 (programVariables := programVariables)
  proof_of_solve_safety_wit_2 : solve_safety_wit_2 (programVariables := programVariables)
  proof_of_solve_safety_wit_3 : solve_safety_wit_3 (programVariables := programVariables)
  proof_of_solve_safety_wit_4 : solve_safety_wit_4 (programVariables := programVariables)
  proof_of_solve_safety_wit_5 : solve_safety_wit_5 (programVariables := programVariables)
  proof_of_solve_safety_wit_6 : solve_safety_wit_6 (programVariables := programVariables)
  proof_of_solve_safety_wit_7 : solve_safety_wit_7 (programVariables := programVariables)
  proof_of_solve_safety_wit_8 : solve_safety_wit_8 (programVariables := programVariables)
  proof_of_solve_safety_wit_9 : solve_safety_wit_9 (programVariables := programVariables)
  proof_of_solve_safety_wit_10 : solve_safety_wit_10 (programVariables := programVariables)
  proof_of_solve_safety_wit_11 : solve_safety_wit_11 (programVariables := programVariables)
  proof_of_solve_safety_wit_12 : solve_safety_wit_12 (programVariables := programVariables)
  proof_of_solve_safety_wit_13 : solve_safety_wit_13 (programVariables := programVariables)
  proof_of_solve_safety_wit_14 : solve_safety_wit_14 (programVariables := programVariables)
  proof_of_solve_safety_wit_15 : solve_safety_wit_15 (programVariables := programVariables)
  proof_of_solve_safety_wit_16 : solve_safety_wit_16 (programVariables := programVariables)
  proof_of_solve_safety_wit_17 : solve_safety_wit_17 (programVariables := programVariables)
  proof_of_solve_safety_wit_18 : solve_safety_wit_18 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_1 : solve_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_2 : solve_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_3 : solve_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_4 : solve_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_5 : solve_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solve_entail_wit_1 : solve_entail_wit_1 (programVariables := programVariables)
  proof_of_solve_entail_wit_2 : solve_entail_wit_2 (programVariables := programVariables)
  proof_of_solve_entail_wit_3 : solve_entail_wit_3 (programVariables := programVariables)
  proof_of_solve_entail_wit_4 : solve_entail_wit_4 (programVariables := programVariables)
  proof_of_solve_entail_wit_5 : solve_entail_wit_5 (programVariables := programVariables)
  proof_of_solve_entail_wit_6_1 : solve_entail_wit_6_1 (programVariables := programVariables)
  proof_of_solve_entail_wit_6_2 : solve_entail_wit_6_2 (programVariables := programVariables)
  proof_of_solve_return_wit_1 : solve_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_goal
