import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Engineering.string.memory_c_program
import SimpleC.EE.LLM_bench.Engineering.string.memory_c_program_spec
import SimpleC.EE.LLM_bench.Engineering.string.string_h_program
import SimpleC.EE.LLM_bench.Engineering.string.stddef_h_program
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.string.memory_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Engineering.string.memory_c_program
open SimpleC.EE.LLM_bench.Engineering.string.string_h_program
open SimpleC.EE.LLM_bench.Engineering.string.stddef_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance memory_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def memcpy_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH2 : (((@Zlength Int) (bytes)) = n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_full dest n)
  ** (charArray.full src n bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memcpy_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full dest (i + 1) (((@sublist Int) ((0 : Int)) (i) (bytes)) ++ ((Znth i bytes (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) n)
  ** (charArray.full src n bytes)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def memcpy_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full dest (i + 1) (((@sublist Int) ((0 : Int)) (i) (bytes)) ++ ((Znth i bytes (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) n)
  ** (charArray.full src n bytes)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def memcpy_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bytes : (List Int)) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH2 : (((@Zlength Int) (bytes)) = n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) ,
  (charArray.undef_full dest n)
  ** (charArray.full src n bytes)
|--
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ”
  &&  (charArray.full dest (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (bytes)))
  ** (charArray.undef_seg dest (0 : Int) n)
  ** (charArray.full src n bytes)
) ∨
(
forall (bytes : (List Int)) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH2 : (((@Zlength Int) (bytes)) = n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (bytes)) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def memcpy_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH2 : (((@Zlength Int) (bytes)) = n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) ,
  (((@sublist Int) ((0 : Int)) ((0 : Int)) (bytes)) = (@List.nil Int))

noncomputable def memcpy_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bytes : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full dest (i + 1) (((@sublist Int) ((0 : Int)) (i) (bytes)) ++ ((Znth i bytes (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) n)
  ** (charArray.full src n bytes)
|--
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ”
  &&  (charArray.full dest (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (bytes)))
  ** (charArray.undef_seg dest (i + 1) n)
  ** (charArray.full src n bytes)
) ∨
(
forall (bytes : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (i) (bytes)) ++ ((Znth i bytes (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (bytes))) ”
  &&  emp
)

noncomputable def memcpy_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  ((((@sublist Int) ((0 : Int)) (i) (bytes)) ++ ((Znth i bytes (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (bytes)))

noncomputable def memcpy_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bytes : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (bytes)))
  ** (charArray.undef_seg dest i n)
  ** (charArray.full src n bytes)
|--
  “ (dest = dest) ”
  &&  (charArray.full dest n bytes)
  ** (charArray.full src n bytes)
) ∨
(
forall (bytes : (List Int)) (dest : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (bytes)))
|--
  (charArray.full dest n bytes)
)

noncomputable def memcpy_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (dest : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (bytes)))
|--
  (charArray.full dest n bytes)

noncomputable def memcpy_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (bytes)))
  ** (charArray.undef_seg dest i n)
  ** (charArray.full src n bytes)
|--
  “ (i < n) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ”
  &&  (((src + (i * sizeof(CHAR)))) # Char |-> ((Znth i bytes (0 : Int))))
  ** (charArray.missing_i src i (0 : Int) n bytes)
  ** (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (bytes)))
  ** (charArray.undef_seg dest i n)

noncomputable def memcpy_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full src n bytes)
  ** (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (bytes)))
  ** (charArray.undef_seg dest i n)
|--
  “ (i < n) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ”
  &&  (((dest + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg dest (i + 1) n)
  ** (charArray.full src n bytes)
  ** (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (bytes)))

noncomputable def memmove_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 1)) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH9 : ((0 : Int) <= source)) (PreH10 : ((0 : Int) <= destination)) (PreH11 : ((source + n) <= ((@Zlength Int) (memory)))) (PreH12 : ((destination + n) <= ((@Zlength Int) (memory)))) (PreH13 : (src = (base + source))) (PreH14 : (dest = (base + destination))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full base ((@Zlength Int) (memory)) memory)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memmove_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = (0 : Int))) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH9 : (((@Zlength Int) (bytes)) = n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_full dest n)
  ** (charArray.full src n bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memmove_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH7 : ((0 : Int) <= destination)) (PreH8 : (destination < source)) (PreH9 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH10 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH11 : (src0 = (base + source))) (PreH12 : (dest0 = (base + destination))) (PreH13 : (value = ((@Znth Int) ((source + i)) (memory) ((0 : Int))))) ,
  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ((@replace_Znth Int) ((i - (-destination))) ((signed_last_nbits (value) (8))) (( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest0))
  ** ((( &( "src" ) )) # Ptr |-> (src0))
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "value" ) )) # Int |-> (value))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def memmove_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH7 : ((0 : Int) <= destination)) (PreH8 : (destination < source)) (PreH9 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH10 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH11 : (src0 = (base + source))) (PreH12 : (dest0 = (base + destination))) (PreH13 : (value = ((@Znth Int) ((source + i)) (memory) ((0 : Int))))) ,
  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ((@replace_Znth Int) ((i - (-destination))) ((signed_last_nbits (value) (8))) (( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest0))
  ** ((( &( "src" ) )) # Ptr |-> (src0))
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "value" ) )) # Int |-> (value))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def memmove_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = (0 : Int))) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH7 : (((@Zlength Int) (bytes)) = n0)) (PreH8 : (value = ((@Znth Int) (i) (bytes) ((0 : Int))))) ,
  (charArray.full dest0 (i + 1) (((@sublist Int) ((0 : Int)) (i) (bytes)) ++ ((signed_last_nbits (value) (8)) :: (@List.nil Int))))
  ** (charArray.undef_seg dest0 (i + 1) n0)
  ** ((( &( "dest" ) )) # Ptr |-> (dest0))
  ** ((( &( "src" ) )) # Ptr |-> (src0))
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (charArray.full src0 n0 bytes)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def memmove_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = (0 : Int))) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH7 : (((@Zlength Int) (bytes)) = n0)) (PreH8 : (value = ((@Znth Int) (i) (bytes) ((0 : Int))))) ,
  (charArray.full dest0 (i + 1) (((@sublist Int) ((0 : Int)) (i) (bytes)) ++ ((signed_last_nbits (value) (8)) :: (@List.nil Int))))
  ** (charArray.undef_seg dest0 (i + 1) n0)
  ** ((( &( "dest" ) )) # Ptr |-> (dest0))
  ** ((( &( "src" ) )) # Ptr |-> (src0))
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (charArray.full src0 n0 bytes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def memmove_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n0)) (PreH5 : (mode = 1)) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH7 : ((0 : Int) <= source)) (PreH8 : (source <= destination)) (PreH9 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH10 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH11 : (src0 = (base + source))) (PreH12 : (dest0 = (base + destination))) ,
  ((( &( "dest" ) )) # Ptr |-> (dest0))
  ** ((( &( "src" ) )) # Ptr |-> (src0))
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memmove_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n0)) (PreH5 : (mode = (0 : Int))) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH7 : (((@Zlength Int) (bytes)) = n0)) ,
  ((( &( "dest" ) )) # Ptr |-> (dest0))
  ** ((( &( "src" ) )) # Ptr |-> (src0))
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg dest0 (0 : Int) i)
  ** (charArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i) ((@sublist Int) (i) (n0) (bytes)))
  ** (charArray.full src0 n0 bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memmove_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  ((( &( "dest" ) )) # Ptr |-> (dest0))
  ** ((( &( "src" ) )) # Ptr |-> (src0))
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def memmove_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  ((( &( "dest" ) )) # Ptr |-> (dest0))
  ** ((( &( "src" ) )) # Ptr |-> (src0))
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def memmove_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = (0 : Int))) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH8 : (((@Zlength Int) (bytes)) = n0)) ,
  ((( &( "dest" ) )) # Ptr |-> (dest0))
  ** ((( &( "src" ) )) # Ptr |-> (src0))
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg dest0 (0 : Int) i)
  ** (charArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i) ((@sublist Int) (i) (n0) (bytes)))
  ** (charArray.full src0 n0 bytes)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def memmove_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = (0 : Int))) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH8 : (((@Zlength Int) (bytes)) = n0)) ,
  ((( &( "dest" ) )) # Ptr |-> (dest0))
  ** ((( &( "src" ) )) # Ptr |-> (src0))
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg dest0 (0 : Int) i)
  ** (charArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i) ((@sublist Int) (i) (n0) (bytes)))
  ** (charArray.full src0 n0 bytes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def memmove_entail_wit_1_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 1)) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH9 : ((0 : Int) <= source)) (PreH10 : ((0 : Int) <= destination)) (PreH11 : ((source + n) <= ((@Zlength Int) (memory)))) (PreH12 : ((destination + n) <= ((@Zlength Int) (memory)))) (PreH13 : (src = (base + source))) (PreH14 : (dest = (base + destination))) ,
  ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full base ((@Zlength Int) (memory)) memory)
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n0) ” &&
  “ (mode = 1) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  memory) ” &&
  “ ((0 : Int) <= destination) ” &&
  “ (destination < source) ” &&
  “ ((source + n0) <= ((@Zlength Int) (memory))) ” &&
  “ ((destination + n0) <= ((@Zlength Int) (memory))) ” &&
  “ (src0 = (base + source)) ” &&
  “ (dest0 = (base + destination)) ”
  &&  ((( &( "dest" ) )) # Ptr |-> (dest0))
  ** ((( &( "src" ) )) # Ptr |-> (src0))
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) ((0 : Int))))
) ∨
(
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 1)) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH9 : ((0 : Int) <= source)) (PreH10 : ((0 : Int) <= destination)) (PreH11 : ((source + n) <= ((@Zlength Int) (memory)))) (PreH12 : ((destination + n) <= ((@Zlength Int) (memory)))) (PreH13 : (src = (base + source))) (PreH14 : (dest = (base + destination))) ,
  (charArray.full base ((@Zlength Int) (memory)) memory)
|--
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) ((0 : Int))))
)

noncomputable def memmove_entail_wit_1_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 1)) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH9 : ((0 : Int) <= source)) (PreH10 : ((0 : Int) <= destination)) (PreH11 : ((source + n) <= ((@Zlength Int) (memory)))) (PreH12 : ((destination + n) <= ((@Zlength Int) (memory)))) (PreH13 : (src = (base + source))) (PreH14 : (dest = (base + destination))) ,
  (charArray.full base ((@Zlength Int) (memory)) memory)
|--
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) ((0 : Int))))

noncomputable def memmove_entail_wit_1_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = (0 : Int))) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH9 : (((@Zlength Int) (bytes)) = n)) ,
  ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_full dest n)
  ** (charArray.full src n bytes)
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n0) ” &&
  “ (mode = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n0) ”
  &&  ((( &( "dest" ) )) # Ptr |-> (dest0))
  ** ((( &( "src" ) )) # Ptr |-> (src0))
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** (charArray.full dest0 (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (bytes)))
  ** (charArray.undef_seg dest0 (0 : Int) n0)
  ** (charArray.full src0 n0 bytes)
) ∨
(
forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = (0 : Int))) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH9 : (((@Zlength Int) (bytes)) = n)) ,
  (charArray.undef_full dest n)
  ** (charArray.full src n bytes)
|--
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (bytes)) = (@List.nil Int)) ”
  &&  (charArray.undef_seg dest0 (0 : Int) n0)
  ** (charArray.full src0 n0 bytes)
)

noncomputable def memmove_entail_wit_1_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = (0 : Int))) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH9 : (((@Zlength Int) (bytes)) = n)) ,
  (charArray.undef_full dest n)
  ** (charArray.full src n bytes)
|--
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (bytes)) = (@List.nil Int)) ”

noncomputable def memmove_entail_wit_1_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = (0 : Int))) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH9 : (((@Zlength Int) (bytes)) = n)) ,
  (charArray.undef_full dest n)
  ** (charArray.full src n bytes)
|--
  (charArray.undef_seg dest0 (0 : Int) n0)
  ** (charArray.full src0 n0 bytes)

noncomputable def memmove_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i < n0)) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n0) ” &&
  “ (mode = 1) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  memory) ” &&
  “ ((0 : Int) <= destination) ” &&
  “ (destination < source) ” &&
  “ ((source + n0) <= ((@Zlength Int) (memory))) ” &&
  “ ((destination + n0) <= ((@Zlength Int) (memory))) ” &&
  “ (src0 = (base + source)) ” &&
  “ (dest0 = (base + destination)) ” &&
  “ ((Znth (i - (-source)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)) (0 : Int)) = ((@Znth Int) ((source + i)) (memory) ((0 : Int)))) ”
  &&  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))
) ∨
(
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i < n0)) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))
|--
  “ ((Znth (i - (-source)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)) (0 : Int)) = ((@Znth Int) ((source + i)) (memory) ((0 : Int)))) ”
  &&  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))
)

noncomputable def memmove_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i < n0)) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))
|--
  “ ((Znth (i - (-source)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)) (0 : Int)) = ((@Znth Int) ((source + i)) (memory) ((0 : Int)))) ”

noncomputable def memmove_entail_wit_2_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i < n0)) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))
|--
  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))

noncomputable def memmove_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i < n0)) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = (0 : Int))) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH8 : (((@Zlength Int) (bytes)) = n0)) ,
  (charArray.full src0 n0 bytes)
  ** (charArray.full dest0 i ((@sublist Int) ((0 : Int)) (i) (bytes)))
  ** (charArray.undef_seg dest0 i n0)
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n0) ” &&
  “ (mode = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n0) ” &&
  “ ((Znth i bytes (0 : Int)) = ((@Znth Int) (i) (bytes) ((0 : Int)))) ”
  &&  (charArray.full dest0 i ((@sublist Int) ((0 : Int)) (i) (bytes)))
  ** (charArray.undef_seg dest0 i n0)
  ** (charArray.full src0 n0 bytes)

noncomputable def memmove_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH7 : ((0 : Int) <= destination)) (PreH8 : (destination < source)) (PreH9 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH10 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH11 : (src0 = (base + source))) (PreH12 : (dest0 = (base + destination))) (PreH13 : (value = ((@Znth Int) ((source + i)) (memory) ((0 : Int))))) ,
  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ((@replace_Znth Int) ((i - (-destination))) ((signed_last_nbits (value) (8))) (( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))))
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n0) ” &&
  “ (mode = 1) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  memory) ” &&
  “ ((0 : Int) <= destination) ” &&
  “ (destination < source) ” &&
  “ ((source + n0) <= ((@Zlength Int) (memory))) ” &&
  “ ((destination + n0) <= ((@Zlength Int) (memory))) ” &&
  “ (src0 = (base + source)) ” &&
  “ (dest0 = (base + destination)) ”
  &&  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) ((i + 1))))
) ∨
(
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH7 : ((0 : Int) <= destination)) (PreH8 : (destination < source)) (PreH9 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH10 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH11 : (src0 = (base + source))) (PreH12 : (dest0 = (base + destination))) (PreH13 : (value = ((@Znth Int) ((source + i)) (memory) ((0 : Int))))) ,
  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ((@replace_Znth Int) ((i - (-destination))) ((signed_last_nbits (value) (8))) (( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))))
|--
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) ((i + 1))))
)

noncomputable def memmove_entail_wit_3_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH7 : ((0 : Int) <= destination)) (PreH8 : (destination < source)) (PreH9 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH10 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH11 : (src0 = (base + source))) (PreH12 : (dest0 = (base + destination))) (PreH13 : (value = ((@Znth Int) ((source + i)) (memory) ((0 : Int))))) ,
  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ((@replace_Znth Int) ((i - (-destination))) ((signed_last_nbits (value) (8))) (( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))))
|--
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) ((i + 1))))

noncomputable def memmove_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = (0 : Int))) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH7 : (((@Zlength Int) (bytes)) = n0)) (PreH8 : (value = ((@Znth Int) (i) (bytes) ((0 : Int))))) ,
  (charArray.full dest0 (i + 1) (((@sublist Int) ((0 : Int)) (i) (bytes)) ++ ((signed_last_nbits (value) (8)) :: (@List.nil Int))))
  ** (charArray.undef_seg dest0 (i + 1) n0)
  ** (charArray.full src0 n0 bytes)
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n0) ” &&
  “ (mode = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n0) ”
  &&  (charArray.full dest0 (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (bytes)))
  ** (charArray.undef_seg dest0 (i + 1) n0)
  ** (charArray.full src0 n0 bytes)
) ∨
(
forall (bytes : (List Int)) (mode : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = (0 : Int))) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH7 : (((@Zlength Int) (bytes)) = n0)) (PreH8 : (value = ((@Znth Int) (i) (bytes) ((0 : Int))))) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (i) (bytes)) ++ ((signed_last_nbits (value) (8)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (bytes))) ”
  &&  emp
)

noncomputable def memmove_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = (0 : Int))) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH7 : (((@Zlength Int) (bytes)) = n0)) (PreH8 : (value = ((@Znth Int) (i) (bytes) ((0 : Int))))) ,
  ((((@sublist Int) ((0 : Int)) (i) (bytes)) ++ ((signed_last_nbits (value) (8)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (bytes)))

noncomputable def memmove_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest >= src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 1)) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH9 : ((0 : Int) <= source)) (PreH10 : ((0 : Int) <= destination)) (PreH11 : ((source + n) <= ((@Zlength Int) (memory)))) (PreH12 : ((destination + n) <= ((@Zlength Int) (memory)))) (PreH13 : (src = (base + source))) (PreH14 : (dest = (base + destination))) ,
  ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full base ((@Zlength Int) (memory)) memory)
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n0) ” &&
  “ (mode = 1) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  memory) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (source <= destination) ” &&
  “ ((source + n0) <= ((@Zlength Int) (memory))) ” &&
  “ ((destination + n0) <= ((@Zlength Int) (memory))) ” &&
  “ (src0 = (base + source)) ” &&
  “ (dest0 = (base + destination)) ”
  &&  ((( &( "dest" ) )) # Ptr |-> (dest0))
  ** ((( &( "src" ) )) # Ptr |-> (src0))
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + n)) ((destination + n)) ((n0 - n))))
) ∨
(
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest >= src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 1)) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH9 : ((0 : Int) <= source)) (PreH10 : ((0 : Int) <= destination)) (PreH11 : ((source + n) <= ((@Zlength Int) (memory)))) (PreH12 : ((destination + n) <= ((@Zlength Int) (memory)))) (PreH13 : (src = (base + source))) (PreH14 : (dest = (base + destination))) ,
  (charArray.full base ((@Zlength Int) (memory)) memory)
|--
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + n)) ((destination + n)) ((n0 - n))))
)

noncomputable def memmove_entail_wit_4_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest >= src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 1)) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH9 : ((0 : Int) <= source)) (PreH10 : ((0 : Int) <= destination)) (PreH11 : ((source + n) <= ((@Zlength Int) (memory)))) (PreH12 : ((destination + n) <= ((@Zlength Int) (memory)))) (PreH13 : (src = (base + source))) (PreH14 : (dest = (base + destination))) ,
  (charArray.full base ((@Zlength Int) (memory)) memory)
|--
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + n)) ((destination + n)) ((n0 - n))))

noncomputable def memmove_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest >= src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = (0 : Int))) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH9 : (((@Zlength Int) (bytes)) = n)) ,
  ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_full dest n)
  ** (charArray.full src n bytes)
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n0) ” &&
  “ (mode = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n0) ”
  &&  ((( &( "dest" ) )) # Ptr |-> (dest0))
  ** ((( &( "src" ) )) # Ptr |-> (src0))
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** (charArray.undef_seg dest0 (0 : Int) n)
  ** (charArray.full (dest0 + (n * sizeof(CHAR))) (n0 - n) ((@sublist Int) (n) (n0) (bytes)))
  ** (charArray.full src0 n0 bytes)
) ∨
(
forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest >= src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = (0 : Int))) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH9 : (((@Zlength Int) (bytes)) = n)) ,
  (charArray.undef_full dest n)
  ** (charArray.full src n bytes)
|--
  “ (((@sublist Int) (n0) (n0) (bytes)) = (@List.nil Int)) ”
  &&  (charArray.undef_seg dest0 (0 : Int) n)
  ** (charArray.full src0 n0 bytes)
)

noncomputable def memmove_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest >= src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = (0 : Int))) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH9 : (((@Zlength Int) (bytes)) = n)) ,
  (charArray.undef_full dest n)
  ** (charArray.full src n bytes)
|--
  “ (((@sublist Int) (n0) (n0) (bytes)) = (@List.nil Int)) ”

noncomputable def memmove_entail_wit_4_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (dest >= src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = (0 : Int))) (PreH8 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH9 : (((@Zlength Int) (bytes)) = n)) ,
  (charArray.undef_full dest n)
  ** (charArray.full src n bytes)
|--
  (charArray.undef_seg dest0 (0 : Int) n)
  ** (charArray.full src0 n0 bytes)

noncomputable def memmove_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) < n0) ” &&
  “ (mode = 1) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  memory) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (source <= destination) ” &&
  “ ((source + n0) <= ((@Zlength Int) (memory))) ” &&
  “ ((destination + n0) <= ((@Zlength Int) (memory))) ” &&
  “ (src0 = (base + source)) ” &&
  “ (dest0 = (base + destination)) ” &&
  “ ((Znth ((i - 1) - (-source)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))) (0 : Int)) = ((@Znth Int) ((source + (i - 1))) (memory) ((0 : Int)))) ”
  &&  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + ((i - 1) + 1))) ((destination + ((i - 1) + 1))) ((n0 - ((i - 1) + 1)))))
) ∨
(
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))
|--
  “ ((Znth ((i - 1) - (-source)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))) (0 : Int)) = ((@Znth Int) ((source + (i - 1))) (memory) ((0 : Int)))) ”
  &&  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + ((i - 1) + 1))) ((destination + ((i - 1) + 1))) ((n0 - ((i - 1) + 1)))))
)

noncomputable def memmove_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))
|--
  “ ((Znth ((i - 1) - (-source)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))) (0 : Int)) = ((@Znth Int) ((source + (i - 1))) (memory) ((0 : Int)))) ”

noncomputable def memmove_entail_wit_5_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))
|--
  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + ((i - 1) + 1))) ((destination + ((i - 1) + 1))) ((n0 - ((i - 1) + 1)))))

noncomputable def memmove_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = (0 : Int))) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH8 : (((@Zlength Int) (bytes)) = n0)) ,
  (charArray.full src0 n0 bytes)
  ** (charArray.undef_seg dest0 (0 : Int) i)
  ** (charArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i) ((@sublist Int) (i) (n0) (bytes)))
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) < n0) ” &&
  “ (mode = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n0) ” &&
  “ ((Znth (i - 1) bytes (0 : Int)) = ((@Znth Int) ((i - 1)) (bytes) ((0 : Int)))) ”
  &&  (charArray.undef_seg dest0 (0 : Int) ((i - 1) + 1))
  ** (charArray.full (dest0 + (((i - 1) + 1) * sizeof(CHAR))) (n0 - ((i - 1) + 1)) ((@sublist Int) (((i - 1) + 1)) (n0) (bytes)))
  ** (charArray.full src0 n0 bytes)
) ∨
(
forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = (0 : Int))) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH8 : (((@Zlength Int) (bytes)) = n0)) ,
  (charArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i) ((@sublist Int) (i) (n0) (bytes)))
|--
  (charArray.full (dest0 + (((i - 1) + 1) * sizeof(CHAR))) (n0 - ((i - 1) + 1)) ((@sublist Int) (((i - 1) + 1)) (n0) (bytes)))
)

noncomputable def memmove_entail_wit_5_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = (0 : Int))) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH8 : (((@Zlength Int) (bytes)) = n0)) ,
  (charArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i) ((@sublist Int) (i) (n0) (bytes)))
|--
  (charArray.full (dest0 + (((i - 1) + 1) * sizeof(CHAR))) (n0 - ((i - 1) + 1)) ((@sublist Int) (((i - 1) + 1)) (n0) (bytes)))

noncomputable def memmove_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH7 : ((0 : Int) <= source)) (PreH8 : (source <= destination)) (PreH9 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH10 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH11 : (src0 = (base + source))) (PreH12 : (dest0 = (base + destination))) (PreH13 : (value = ((@Znth Int) ((source + i)) (memory) ((0 : Int))))) ,
  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ((@replace_Znth Int) ((i - (-destination))) ((signed_last_nbits (value) (8))) (( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + (i + 1))) ((destination + (i + 1))) ((n0 - (i + 1)))))))
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n0) ” &&
  “ (mode = 1) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  memory) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (source <= destination) ” &&
  “ ((source + n0) <= ((@Zlength Int) (memory))) ” &&
  “ ((destination + n0) <= ((@Zlength Int) (memory))) ” &&
  “ (src0 = (base + source)) ” &&
  “ (dest0 = (base + destination)) ”
  &&  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))
) ∨
(
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH7 : ((0 : Int) <= source)) (PreH8 : (source <= destination)) (PreH9 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH10 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH11 : (src0 = (base + source))) (PreH12 : (dest0 = (base + destination))) (PreH13 : (value = ((@Znth Int) ((source + i)) (memory) ((0 : Int))))) ,
  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ((@replace_Znth Int) ((i - (-destination))) ((signed_last_nbits (value) (8))) (( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + (i + 1))) ((destination + (i + 1))) ((n0 - (i + 1)))))))
|--
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))
)

noncomputable def memmove_entail_wit_6_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH7 : ((0 : Int) <= source)) (PreH8 : (source <= destination)) (PreH9 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH10 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH11 : (src0 = (base + source))) (PreH12 : (dest0 = (base + destination))) (PreH13 : (value = ((@Znth Int) ((source + i)) (memory) ((0 : Int))))) ,
  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ((@replace_Znth Int) ((i - (-destination))) ((signed_last_nbits (value) (8))) (( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + (i + 1))) ((destination + (i + 1))) ((n0 - (i + 1)))))))
|--
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))

noncomputable def memmove_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = (0 : Int))) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH7 : (((@Zlength Int) (bytes)) = n0)) (PreH8 : (value = ((@Znth Int) (i) (bytes) ((0 : Int))))) ,
  (charArray.undef_seg dest0 (0 : Int) i)
  ** (((dest0 + (i * sizeof(CHAR)))) # Char |-> ((signed_last_nbits (value) (8))))
  ** (charArray.full (dest0 + ((i + 1) * sizeof(CHAR))) (n0 - (i + 1)) ((@sublist Int) ((i + 1)) (n0) (bytes)))
  ** (charArray.full src0 n0 bytes)
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n0) ” &&
  “ (mode = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n0) ”
  &&  (charArray.undef_seg dest0 (0 : Int) i)
  ** (charArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i) ((@sublist Int) (i) (n0) (bytes)))
  ** (charArray.full src0 n0 bytes)
) ∨
(
forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = (0 : Int))) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH7 : (((@Zlength Int) (bytes)) = n0)) (PreH8 : (value = ((@Znth Int) (i) (bytes) ((0 : Int))))) ,
  (((dest0 + (i * sizeof(CHAR)))) # Char |-> ((signed_last_nbits (value) (8))))
  ** (charArray.full (dest0 + ((i + 1) * sizeof(CHAR))) (n0 - (i + 1)) ((@sublist Int) ((i + 1)) (n0) (bytes)))
|--
  (charArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i) ((@sublist Int) (i) (n0) (bytes)))
)

noncomputable def memmove_entail_wit_6_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = (0 : Int))) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH7 : (((@Zlength Int) (bytes)) = n0)) (PreH8 : (value = ((@Znth Int) (i) (bytes) ((0 : Int))))) ,
  (((dest0 + (i * sizeof(CHAR)))) # Char |-> ((signed_last_nbits (value) (8))))
  ** (charArray.full (dest0 + ((i + 1) * sizeof(CHAR))) (n0 - (i + 1)) ((@sublist Int) ((i + 1)) (n0) (bytes)))
|--
  (charArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i) ((@sublist Int) (i) (n0) (bytes)))

noncomputable def memmove_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i >= n0)) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))
|--
  “ (dest0 = dest0) ” &&
  “ (mode = 1) ”
  &&  (charArray.full base ((@Zlength Int) (memory)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (n0)))
) ∨
(
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i >= n0)) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))
|--
  (charArray.full base ((@Zlength Int) (memory)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (n0)))
)

noncomputable def memmove_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i >= n0)) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))
|--
  (charArray.full base ((@Zlength Int) (memory)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (n0)))

noncomputable def memmove_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i >= n0)) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = (0 : Int))) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH8 : (((@Zlength Int) (bytes)) = n0)) ,
  (charArray.full dest0 i ((@sublist Int) ((0 : Int)) (i) (bytes)))
  ** (charArray.undef_seg dest0 i n0)
  ** (charArray.full src0 n0 bytes)
|--
  “ (dest0 = dest0) ” &&
  “ (mode = (0 : Int)) ”
  &&  (charArray.full dest0 n0 bytes)
  ** (charArray.full src0 n0 bytes)
) ∨
(
forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i >= n0)) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = (0 : Int))) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH8 : (((@Zlength Int) (bytes)) = n0)) ,
  (charArray.full dest0 i ((@sublist Int) ((0 : Int)) (i) (bytes)))
|--
  (charArray.full dest0 n0 bytes)
)

noncomputable def memmove_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i >= n0)) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = (0 : Int))) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH8 : (((@Zlength Int) (bytes)) = n0)) ,
  (charArray.full dest0 i ((@sublist Int) ((0 : Int)) (i) (bytes)))
|--
  (charArray.full dest0 n0 bytes)

noncomputable def memmove_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))
|--
  “ (dest0 = dest0) ” &&
  “ (mode = 1) ”
  &&  (charArray.full base ((@Zlength Int) (memory)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (n0)))
) ∨
(
forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))
|--
  (charArray.full base ((@Zlength Int) (memory)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (n0)))
)

noncomputable def memmove_return_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))
|--
  (charArray.full base ((@Zlength Int) (memory)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (n0)))

noncomputable def memmove_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = (0 : Int))) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH8 : (((@Zlength Int) (bytes)) = n0)) ,
  (charArray.undef_seg dest0 (0 : Int) i)
  ** (charArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i) ((@sublist Int) (i) (n0) (bytes)))
  ** (charArray.full src0 n0 bytes)
|--
  “ (dest0 = dest0) ” &&
  “ (mode = (0 : Int)) ”
  &&  (charArray.full dest0 n0 bytes)
  ** (charArray.full src0 n0 bytes)
) ∨
(
forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = (0 : Int))) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH8 : (((@Zlength Int) (bytes)) = n0)) ,
  (charArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i) ((@sublist Int) (i) (n0) (bytes)))
|--
  (charArray.full dest0 n0 bytes)
)

noncomputable def memmove_return_wit_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = (0 : Int))) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH8 : (((@Zlength Int) (bytes)) = n0)) ,
  (charArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i) ((@sublist Int) (i) (n0) (bytes)))
|--
  (charArray.full dest0 n0 bytes)

noncomputable def memmove_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i < n0)) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))
|--
  “ (i < n0) ” &&
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n0) ” &&
  “ (mode = 1) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  memory) ” &&
  “ ((0 : Int) <= destination) ” &&
  “ (destination < source) ” &&
  “ ((source + n0) <= ((@Zlength Int) (memory))) ” &&
  “ ((destination + n0) <= ((@Zlength Int) (memory))) ” &&
  “ (src0 = (base + source)) ” &&
  “ (dest0 = (base + destination)) ”
  &&  (((src0 + (i * sizeof(CHAR)))) # Char |-> ((Znth (i - (-source)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)) (0 : Int))))
  ** (charArray.missing_i src0 i (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))

noncomputable def memmove_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i < n0)) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = (0 : Int))) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH8 : (((@Zlength Int) (bytes)) = n0)) ,
  (charArray.full dest0 i ((@sublist Int) ((0 : Int)) (i) (bytes)))
  ** (charArray.undef_seg dest0 i n0)
  ** (charArray.full src0 n0 bytes)
|--
  “ (i < n0) ” &&
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n0) ” &&
  “ (mode = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n0) ”
  &&  (((src0 + (i * sizeof(CHAR)))) # Char |-> ((Znth i bytes (0 : Int))))
  ** (charArray.missing_i src0 i (0 : Int) n0 bytes)
  ** (charArray.full dest0 i ((@sublist Int) ((0 : Int)) (i) (bytes)))
  ** (charArray.undef_seg dest0 i n0)

noncomputable def memmove_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH7 : ((0 : Int) <= destination)) (PreH8 : (destination < source)) (PreH9 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH10 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH11 : (src0 = (base + source))) (PreH12 : (dest0 = (base + destination))) (PreH13 : (value = ((@Znth Int) ((source + i)) (memory) ((0 : Int))))) ,
  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n0) ” &&
  “ (mode = 1) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  memory) ” &&
  “ ((0 : Int) <= destination) ” &&
  “ (destination < source) ” &&
  “ ((source + n0) <= ((@Zlength Int) (memory))) ” &&
  “ ((destination + n0) <= ((@Zlength Int) (memory))) ” &&
  “ (src0 = (base + source)) ” &&
  “ (dest0 = (base + destination)) ” &&
  “ (value = ((@Znth Int) ((source + i)) (memory) ((0 : Int)))) ”
  &&  (((dest0 + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dest0 i (-destination) (((@Zlength Int) (memory)) - destination) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (i)))

noncomputable def memmove_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = (0 : Int))) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH7 : (((@Zlength Int) (bytes)) = n0)) (PreH8 : (value = ((@Znth Int) (i) (bytes) ((0 : Int))))) ,
  (charArray.full dest0 i ((@sublist Int) ((0 : Int)) (i) (bytes)))
  ** (charArray.undef_seg dest0 i n0)
  ** (charArray.full src0 n0 bytes)
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n0) ” &&
  “ (mode = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n0) ” &&
  “ (value = ((@Znth Int) (i) (bytes) ((0 : Int)))) ”
  &&  (((dest0 + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg dest0 (i + 1) n0)
  ** (charArray.full dest0 i ((@sublist Int) ((0 : Int)) (i) (bytes)))
  ** (charArray.full src0 n0 bytes)

noncomputable def memmove_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH8 : ((0 : Int) <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH11 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH12 : (src0 = (base + source))) (PreH13 : (dest0 = (base + destination))) ,
  (charArray.seg src0 (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))
|--
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n0) ” &&
  “ (mode = 1) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  memory) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (source <= destination) ” &&
  “ ((source + n0) <= ((@Zlength Int) (memory))) ” &&
  “ ((destination + n0) <= ((@Zlength Int) (memory))) ” &&
  “ (src0 = (base + source)) ” &&
  “ (dest0 = (base + destination)) ”
  &&  (((src0 + ((i - 1) * sizeof(CHAR)))) # Char |-> ((Znth ((i - 1) - (-source)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))) (0 : Int))))
  ** (charArray.missing_i src0 (i - 1) (-source) (((@Zlength Int) (memory)) - source) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + i)) ((destination + i)) ((n0 - i))))

noncomputable def memmove_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((0 : Int) <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = (0 : Int))) (PreH7 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH8 : (((@Zlength Int) (bytes)) = n0)) ,
  (charArray.undef_seg dest0 (0 : Int) i)
  ** (charArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i) ((@sublist Int) (i) (n0) (bytes)))
  ** (charArray.full src0 n0 bytes)
|--
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n0) ” &&
  “ (mode = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n0) ”
  &&  (((src0 + ((i - 1) * sizeof(CHAR)))) # Char |-> ((Znth (i - 1) bytes (0 : Int))))
  ** (charArray.missing_i src0 (i - 1) (0 : Int) n0 bytes)
  ** (charArray.undef_seg dest0 (0 : Int) i)
  ** (charArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i) ((@sublist Int) (i) (n0) (bytes)))

noncomputable def memmove_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (memory : (List Int)) (base : Int) (source : Int) (destination : Int) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  memory)) (PreH7 : ((0 : Int) <= source)) (PreH8 : (source <= destination)) (PreH9 : ((source + n0) <= ((@Zlength Int) (memory)))) (PreH10 : ((destination + n0) <= ((@Zlength Int) (memory)))) (PreH11 : (src0 = (base + source))) (PreH12 : (dest0 = (base + destination))) (PreH13 : (value = ((@Znth Int) ((source + i)) (memory) ((0 : Int))))) ,
  (charArray.seg dest0 (-destination) (((@Zlength Int) (memory)) - destination) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + (i + 1))) ((destination + (i + 1))) ((n0 - (i + 1)))))
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n0) ” &&
  “ (mode = 1) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  memory) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (source <= destination) ” &&
  “ ((source + n0) <= ((@Zlength Int) (memory))) ” &&
  “ ((destination + n0) <= ((@Zlength Int) (memory))) ” &&
  “ (src0 = (base + source)) ” &&
  “ (dest0 = (base + destination)) ” &&
  “ (value = ((@Znth Int) ((source + i)) (memory) ((0 : Int)))) ”
  &&  (((dest0 + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dest0 i (-destination) (((@Zlength Int) (memory)) - destination) ( SimpleC.stdlib.string_lib.memmove_content  (memory) ((source + (i + 1))) ((destination + (i + 1))) ((n0 - (i + 1)))))

noncomputable def memmove_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (mode : Int) (dest0 : Int) (src0 : Int) (n0 : Int) (i : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = (0 : Int))) (PreH6 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH7 : (((@Zlength Int) (bytes)) = n0)) (PreH8 : (value = ((@Znth Int) (i) (bytes) ((0 : Int))))) ,
  (charArray.undef_seg dest0 (0 : Int) (i + 1))
  ** (charArray.full (dest0 + ((i + 1) * sizeof(CHAR))) (n0 - (i + 1)) ((@sublist Int) ((i + 1)) (n0) (bytes)))
  ** (charArray.full src0 n0 bytes)
|--
  “ ((0 : Int) <= n0) ” &&
  “ (n0 < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n0) ” &&
  “ (mode = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n0) ” &&
  “ (value = ((@Znth Int) (i) (bytes) ((0 : Int)))) ”
  &&  (((dest0 + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_missing_i dest0 i (0 : Int) (i + 1))
  ** (charArray.full (dest0 + ((i + 1) * sizeof(CHAR))) (n0 - (i + 1)) ((@sublist Int) ((i + 1)) (n0) (bytes)))
  ** (charArray.full src0 n0 bytes)

noncomputable def memset_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s : Int) (c : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : ((0 : Int) <= c)) (PreH4 : (c <= 127)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_full s n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memset_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full s (i + 1) (((@repeat_Z Int) (c) (i)) ++ (c :: (@List.nil Int))))
  ** (charArray.undef_seg s (i + 1) n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def memset_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full s (i + 1) (((@repeat_Z Int) (c) (i)) ++ (c :: (@List.nil Int))))
  ** (charArray.undef_seg s (i + 1) n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def memset_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (s : Int) (c : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : ((0 : Int) <= c)) (PreH4 : (c <= 127)) ,
  (charArray.undef_full s n)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 127) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ”
  &&  (charArray.full s (0 : Int) ((@repeat_Z Int) (c) ((0 : Int))))
  ** (charArray.undef_seg s (0 : Int) n)
) ∨
(
forall (c : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : ((0 : Int) <= c)) (PreH4 : (c <= 127)) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) (c) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def memset_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (c : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : ((0 : Int) <= c)) (PreH4 : (c <= 127)) ,
  (((@repeat_Z Int) (c) ((0 : Int))) = (@List.nil Int))

noncomputable def memset_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full s (i + 1) (((@repeat_Z Int) (c) (i)) ++ (c :: (@List.nil Int))))
  ** (charArray.undef_seg s (i + 1) n)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 127) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ”
  &&  (charArray.full s (i + 1) ((@repeat_Z Int) (c) ((i + 1))))
  ** (charArray.undef_seg s (i + 1) n)
) ∨
(
forall (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) (c) (i)) ++ (c :: (@List.nil Int))) = ((@repeat_Z Int) (c) ((i + 1)))) ”
  &&  emp
)

noncomputable def memset_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  ((((@repeat_Z Int) (c) (i)) ++ (c :: (@List.nil Int))) = ((@repeat_Z Int) (c) ((i + 1))))

noncomputable def memset_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full s i ((@repeat_Z Int) (c) (i)))
  ** (charArray.undef_seg s i n)
|--
  “ (s = s) ”
  &&  (charArray.full s n ((@repeat_Z Int) (c) (n)))
) ∨
(
forall (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full s i ((@repeat_Z Int) (c) (i)))
|--
  (charArray.full s n ((@repeat_Z Int) (c) (n)))
)

noncomputable def memset_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full s i ((@repeat_Z Int) (c) (i)))
|--
  (charArray.full s n ((@repeat_Z Int) (c) (n)))

noncomputable def memset_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.memory_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) ,
  (charArray.full s i ((@repeat_Z Int) (c) (i)))
  ** (charArray.undef_seg s i n)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 127) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg s (i + 1) n)
  ** (charArray.full s i ((@repeat_Z Int) (c) (i)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_memcpy_safety_wit_1 : memcpy_safety_wit_1 (programVariables := programVariables)
  proof_of_memcpy_safety_wit_2 : memcpy_safety_wit_2 (programVariables := programVariables)
  proof_of_memcpy_safety_wit_3 : memcpy_safety_wit_3 (programVariables := programVariables)
  proof_of_memcpy_partial_solve_wit_1 : memcpy_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_memcpy_partial_solve_wit_2 : memcpy_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_memmove_safety_wit_1 : memmove_safety_wit_1 (programVariables := programVariables)
  proof_of_memmove_safety_wit_2 : memmove_safety_wit_2 (programVariables := programVariables)
  proof_of_memmove_safety_wit_3 : memmove_safety_wit_3 (programVariables := programVariables)
  proof_of_memmove_safety_wit_4 : memmove_safety_wit_4 (programVariables := programVariables)
  proof_of_memmove_safety_wit_5 : memmove_safety_wit_5 (programVariables := programVariables)
  proof_of_memmove_safety_wit_6 : memmove_safety_wit_6 (programVariables := programVariables)
  proof_of_memmove_safety_wit_7 : memmove_safety_wit_7 (programVariables := programVariables)
  proof_of_memmove_safety_wit_8 : memmove_safety_wit_8 (programVariables := programVariables)
  proof_of_memmove_safety_wit_9 : memmove_safety_wit_9 (programVariables := programVariables)
  proof_of_memmove_safety_wit_10 : memmove_safety_wit_10 (programVariables := programVariables)
  proof_of_memmove_safety_wit_11 : memmove_safety_wit_11 (programVariables := programVariables)
  proof_of_memmove_safety_wit_12 : memmove_safety_wit_12 (programVariables := programVariables)
  proof_of_memmove_entail_wit_2_2 : memmove_entail_wit_2_2 (programVariables := programVariables)
  proof_of_memmove_partial_solve_wit_1 : memmove_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_memmove_partial_solve_wit_2 : memmove_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_memmove_partial_solve_wit_3 : memmove_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_memmove_partial_solve_wit_4 : memmove_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_memmove_partial_solve_wit_5 : memmove_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_memmove_partial_solve_wit_6 : memmove_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_memmove_partial_solve_wit_7 : memmove_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_memmove_partial_solve_wit_8 : memmove_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_memset_safety_wit_1 : memset_safety_wit_1 (programVariables := programVariables)
  proof_of_memset_safety_wit_2 : memset_safety_wit_2 (programVariables := programVariables)
  proof_of_memset_safety_wit_3 : memset_safety_wit_3 (programVariables := programVariables)
  proof_of_memset_partial_solve_wit_1 : memset_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_memcpy_entail_wit_1 : memcpy_entail_wit_1 (programVariables := programVariables)
  proof_of_memcpy_entail_wit_2 : memcpy_entail_wit_2 (programVariables := programVariables)
  proof_of_memcpy_return_wit_1 : memcpy_return_wit_1 (programVariables := programVariables)
  proof_of_memmove_entail_wit_1_1 : memmove_entail_wit_1_1 (programVariables := programVariables)
  proof_of_memmove_entail_wit_1_2 : memmove_entail_wit_1_2 (programVariables := programVariables)
  proof_of_memmove_entail_wit_2_1 : memmove_entail_wit_2_1 (programVariables := programVariables)
  proof_of_memmove_entail_wit_3_1 : memmove_entail_wit_3_1 (programVariables := programVariables)
  proof_of_memmove_entail_wit_3_2 : memmove_entail_wit_3_2 (programVariables := programVariables)
  proof_of_memmove_entail_wit_4_1 : memmove_entail_wit_4_1 (programVariables := programVariables)
  proof_of_memmove_entail_wit_4_2 : memmove_entail_wit_4_2 (programVariables := programVariables)
  proof_of_memmove_entail_wit_5_1 : memmove_entail_wit_5_1 (programVariables := programVariables)
  proof_of_memmove_entail_wit_5_2 : memmove_entail_wit_5_2 (programVariables := programVariables)
  proof_of_memmove_entail_wit_6_1 : memmove_entail_wit_6_1 (programVariables := programVariables)
  proof_of_memmove_entail_wit_6_2 : memmove_entail_wit_6_2 (programVariables := programVariables)
  proof_of_memmove_return_wit_1 : memmove_return_wit_1 (programVariables := programVariables)
  proof_of_memmove_return_wit_2 : memmove_return_wit_2 (programVariables := programVariables)
  proof_of_memmove_return_wit_3 : memmove_return_wit_3 (programVariables := programVariables)
  proof_of_memmove_return_wit_4 : memmove_return_wit_4 (programVariables := programVariables)
  proof_of_memset_entail_wit_1 : memset_entail_wit_1 (programVariables := programVariables)
  proof_of_memset_entail_wit_2 : memset_entail_wit_2 (programVariables := programVariables)
  proof_of_memset_return_wit_1 : memset_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Engineering.string.memory_goal
