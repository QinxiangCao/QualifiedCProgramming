import SimpleC.SL.LeanPrinterPrelude
import SimpleC.stdlib.glibc.strlen_word_c_program
import SimpleC.stdlib.glibc.strlen_word_c_program_spec
import SimpleC.stdlib.glibc.strlen_word_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.strlen_word_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.glibc.strlen_word_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv va vt).cenv_ptr_size = 8 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance strlen_word_goalSacContext : SacContext := ⟨Snaive_C_Rules64⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch64⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.LittleEndian⟩
private abbrev generatedRules : AggregateRules :=
  { toSeparationLogicSig := SacContext.rules,
    Arch := SacContext.arch, Endian := SacContext.endian }

private noncomputable abbrev generatedStoreString := generatedRules.store_string
private noncomputable abbrev generatedStoreStringLit := generatedRules.store_stringLit
private noncomputable abbrev charArray := Snaive_C_Rules64.CharArray
private noncomputable abbrev charArray2 := Snaive_C_Rules64.CharArray2
private noncomputable abbrev charArray3 := Snaive_C_Rules64.CharArray3
private noncomputable abbrev charPtrArray2 := Snaive_C_Rules64.CharPtrArray2
private noncomputable abbrev ucharArray := Snaive_C_Rules64.UCharArray
private noncomputable abbrev ucharArray2 := Snaive_C_Rules64.UCharArray2
private noncomputable abbrev ucharArray3 := Snaive_C_Rules64.UCharArray3
private noncomputable abbrev ucharPtrArray2 := Snaive_C_Rules64.UCharPtrArray2
private noncomputable abbrev shortArray := Snaive_C_Rules64.ShortArray
private noncomputable abbrev shortArray2 := Snaive_C_Rules64.ShortArray2
private noncomputable abbrev shortArray3 := Snaive_C_Rules64.ShortArray3
private noncomputable abbrev shortPtrArray2 := Snaive_C_Rules64.ShortPtrArray2
private noncomputable abbrev ushortArray := Snaive_C_Rules64.UShortArray
private noncomputable abbrev ushortArray2 := Snaive_C_Rules64.UShortArray2
private noncomputable abbrev ushortArray3 := Snaive_C_Rules64.UShortArray3
private noncomputable abbrev ushortPtrArray2 := Snaive_C_Rules64.UShortPtrArray2
private noncomputable abbrev intArray := Snaive_C_Rules64.IntArray
private noncomputable abbrev intArray2 := Snaive_C_Rules64.IntArray2
private noncomputable abbrev intArray3 := Snaive_C_Rules64.IntArray3
private noncomputable abbrev intPtrArray2 := Snaive_C_Rules64.IntPtrArray2
private noncomputable abbrev uintArray := Snaive_C_Rules64.UIntArray
private noncomputable abbrev uintArray2 := Snaive_C_Rules64.UIntArray2
private noncomputable abbrev uintArray3 := Snaive_C_Rules64.UIntArray3
private noncomputable abbrev uintPtrArray2 := Snaive_C_Rules64.UIntPtrArray2
private noncomputable abbrev int64Array := Snaive_C_Rules64.Int64Array
private noncomputable abbrev int64Array2 := Snaive_C_Rules64.Int64Array2
private noncomputable abbrev int64Array3 := Snaive_C_Rules64.Int64Array3
private noncomputable abbrev int64PtrArray2 := Snaive_C_Rules64.Int64PtrArray2
private noncomputable abbrev uint64Array := Snaive_C_Rules64.UInt64Array
private noncomputable abbrev uint64Array2 := Snaive_C_Rules64.UInt64Array2
private noncomputable abbrev uint64Array3 := Snaive_C_Rules64.UInt64Array3
private noncomputable abbrev uint64PtrArray2 := Snaive_C_Rules64.UInt64PtrArray2
private noncomputable abbrev boolArray := Snaive_C_Rules64.BoolArray
private noncomputable abbrev boolArray2 := Snaive_C_Rules64.BoolArray2
private noncomputable abbrev boolArray3 := Snaive_C_Rules64.BoolArray3
private noncomputable abbrev int128Array := Snaive_C_Rules64.Int128Array
private noncomputable abbrev int128Array2 := Snaive_C_Rules64.Int128Array2
private noncomputable abbrev int128Array3 := Snaive_C_Rules64.Int128Array3
private noncomputable abbrev uint128Array := Snaive_C_Rules64.UInt128Array
private noncomputable abbrev uint128Array2 := Snaive_C_Rules64.UInt128Array2
private noncomputable abbrev uint128Array3 := Snaive_C_Rules64.UInt128Array3
private noncomputable abbrev floatArray := Snaive_C_Rules64.FloatArray
private noncomputable abbrev floatArray2 := Snaive_C_Rules64.FloatArray2
private noncomputable abbrev floatArray3 := Snaive_C_Rules64.FloatArray3
private noncomputable abbrev doubleArray := Snaive_C_Rules64.DoubleArray
private noncomputable abbrev doubleArray2 := Snaive_C_Rules64.DoubleArray2
private noncomputable abbrev doubleArray3 := Snaive_C_Rules64.DoubleArray3
private noncomputable abbrev longDoubleArray := Snaive_C_Rules64.LongDoubleArray
private noncomputable abbrev longDoubleArray2 := Snaive_C_Rules64.LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := Snaive_C_Rules64.LongDoubleArray3
private noncomputable abbrev ptrArray := Snaive_C_Rules64.PtrArray
private noncomputable abbrev ptrArray2 := Snaive_C_Rules64.PtrArray2
private noncomputable abbrev ptrArray3 := Snaive_C_Rules64.PtrArray3
private noncomputable abbrev ptrPtrArray2 := Snaive_C_Rules64.PtrPtrArray2
private noncomputable abbrev store_string := Snaive_C_Rules64.store_string

private noncomputable abbrev store_stringLit := Snaive_C_Rules64.store_stringLit

noncomputable def sl_load_word_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (s : Int) (capacity : Int) (bytes : (List Int)) (p : Int) ,
forall (PreH1 : ((0 : Int) <= s)) (PreH2 : (s <= ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)))) (PreH3 : ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) + 8) <= (s + capacity))) (PreH4 : ((s + capacity) <= 18446744073709551615)) (PreH5 : ((Z.rem ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) 8) = (0 : Int))) ,
  (ucharArray.full s capacity bytes)
|--
  EX word : Int,
  “ (((@Zlength Int) (bytes)) = capacity) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p))) ” &&
  “ ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) + 8) <= (s + capacity)) ” &&
  “ ((s + capacity) <= 18446744073709551615) ” &&
  “ ((Z.rem ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) 8) = (0 : Int)) ” &&
  “ ((0 : Int) <= word) ” &&
  “ (word <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  word bytes (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s)) ”
  &&  ((p) # UInt64 |-> (word))
  ** (ucharArray.seg s (0 : Int) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) ((@sublist Int) ((0 : Int)) ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s)) (bytes)))
  ** (ucharArray.seg s ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) + 8) capacity ((@sublist Int) (((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) + 8)) (capacity) (bytes)))
) ∨
(
forall (s : Int) (capacity : Int) (bytes : (List Int)) (p : Int) ,
forall (PreH1 : ((0 : Int) <= s)) (PreH2 : (s <= ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)))) (PreH3 : ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) + 8) <= (s + capacity))) (PreH4 : ((s + capacity) <= 18446744073709551615)) (PreH5 : ((Z.rem ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) 8) = (0 : Int))) ,
  (ucharArray.full s capacity bytes)
|--
  EX word : Int,
  “ (((@Zlength Int) (bytes)) = capacity) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p))) ” &&
  “ ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) + 8) <= (s + capacity)) ” &&
  “ ((s + capacity) <= 18446744073709551615) ” &&
  “ ((Z.rem ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) 8) = (0 : Int)) ” &&
  “ ((0 : Int) <= word) ” &&
  “ (word <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  word bytes (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s)) ”
  &&  ((p) # UInt64 |-> (word))
  ** (ucharArray.seg s (0 : Int) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) ((@sublist Int) ((0 : Int)) ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s)) (bytes)))
  ** (ucharArray.seg s ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) + 8) capacity ((@sublist Int) (((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) + 8)) (capacity) (bytes)))
)

noncomputable def sl_load_word_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (s : Int) (capacity : Int) (bytes : (List Int)) (p : Int) (word : Int) ,
forall (PreH1 : (((@Zlength Int) (bytes)) = capacity)) (PreH2 : ((0 : Int) <= s)) (PreH3 : (s <= ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)))) (PreH4 : ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) + 8) <= (s + capacity))) (PreH5 : ((s + capacity) <= 18446744073709551615)) (PreH6 : ((Z.rem ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) 8) = (0 : Int))) (PreH7 : ((0 : Int) <= word)) (PreH8 : (word <= 18446744073709551615)) (PreH9 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  word bytes (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) ,
  ((p) # UInt64 |-> (word))
  ** (ucharArray.seg s (0 : Int) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) ((@sublist Int) ((0 : Int)) ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s)) (bytes)))
  ** (ucharArray.seg s ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) + 8) capacity ((@sublist Int) (((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) + 8)) (capacity) (bytes)))
|--
  “ ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  word bytes (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s)) ” &&
  “ ((0 : Int) <= word) ” &&
  “ (word <= 18446744073709551615) ”
  &&  (ucharArray.full s capacity bytes)
) ∨
(
forall (s : Int) (capacity : Int) (bytes : (List Int)) (p : Int) (word : Int) ,
forall (PreH1 : (word <= 18446744073709551615)) (PreH2 : (word >= (0 : Int))) (PreH3 : (((@Zlength Int) (bytes)) = capacity)) (PreH4 : ((0 : Int) <= s)) (PreH5 : (s <= ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)))) (PreH6 : ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) + 8) <= (s + capacity))) (PreH7 : ((s + capacity) <= 18446744073709551615)) (PreH8 : ((Z.rem ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) 8) = (0 : Int))) (PreH9 : ((0 : Int) <= word)) (PreH10 : (word <= 18446744073709551615)) (PreH11 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  word bytes (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) ,
  ((p) # UInt64 |-> (word))
  ** (ucharArray.seg s (0 : Int) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) ((@sublist Int) ((0 : Int)) ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s)) (bytes)))
  ** (ucharArray.seg s ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) + 8) capacity ((@sublist Int) (((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) + 8)) (capacity) (bytes)))
|--
  (ucharArray.full s capacity bytes)
)

noncomputable def sl_load_word_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s : Int) (capacity : Int) (bytes : (List Int)) (p : Int) (word : Int) ,
forall (PreH1 : (word <= 18446744073709551615)) (PreH2 : (word >= (0 : Int))) (PreH3 : (((@Zlength Int) (bytes)) = capacity)) (PreH4 : ((0 : Int) <= s)) (PreH5 : (s <= ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)))) (PreH6 : ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) + 8) <= (s + capacity))) (PreH7 : ((s + capacity) <= 18446744073709551615)) (PreH8 : ((Z.rem ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) 8) = (0 : Int))) (PreH9 : ((0 : Int) <= word)) (PreH10 : (word <= 18446744073709551615)) (PreH11 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  word bytes (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) ,
  ((p) # UInt64 |-> (word))
  ** (ucharArray.seg s (0 : Int) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) ((@sublist Int) ((0 : Int)) ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s)) (bytes)))
  ** (ucharArray.seg s ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) + 8) capacity ((@sublist Int) (((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s) + 8)) (capacity) (bytes)))
|--
  (ucharArray.full s capacity bytes)

noncomputable def sl_first_zero_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) ,
forall (PreH1 : ((0 : Int) <= start)) (PreH2 : (start < 8)) (PreH3 : ((0 : Int) <= w)) (PreH4 : (w <= 18446744073709551615)) ,
  ((( &( "i" ) )) # UInt64 |->_)
  ** ((( &( "w" ) )) # UInt64 |-> (w))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sl_first_zero_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < start)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= start)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) ,
  ((( &( "w" ) )) # UInt64 |-> (w))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "i" ) )) # UInt64 |-> (i))
  ** ((( &( "v" ) )) # UInt64 |-> (v))
|--
  “ (256 ≠ (0 : Int)) ”

noncomputable def sl_first_zero_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < start)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= start)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) ,
  ((( &( "w" ) )) # UInt64 |-> (w))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "i" ) )) # UInt64 |-> (i))
  ** ((( &( "v" ) )) # UInt64 |-> (v))
|--
  “ (256 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 256) ”

noncomputable def sl_first_zero_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < start)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= start)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) ,
  ((( &( "w" ) )) # UInt64 |-> (w))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "i" ) )) # UInt64 |-> (i))
  ** ((( &( "v" ) )) # UInt64 |-> ((Z.quot v 256)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sl_first_zero_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= start)) (PreH2 : (start < 8)) (PreH3 : (start <= i)) (PreH4 : (i <= 8)) (PreH5 : ((0 : Int) <= w)) (PreH6 : (w <= 18446744073709551615)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v <= 18446744073709551615)) (PreH9 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH10 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  ((( &( "w" ) )) # UInt64 |-> (w))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "i" ) )) # UInt64 |-> (i))
  ** ((( &( "v" ) )) # UInt64 |-> (v))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def sl_first_zero_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < 8)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : (start <= i)) (PreH5 : (i <= 8)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH11 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  ((( &( "w" ) )) # UInt64 |-> (w))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "i" ) )) # UInt64 |-> (i))
  ** ((( &( "v" ) )) # UInt64 |-> (v))
|--
  “ (256 ≠ (0 : Int)) ”

noncomputable def sl_first_zero_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < 8)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : (start <= i)) (PreH5 : (i <= 8)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH11 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  ((( &( "w" ) )) # UInt64 |-> (w))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "i" ) )) # UInt64 |-> (i))
  ** ((( &( "v" ) )) # UInt64 |-> (v))
|--
  “ (256 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 256) ”

noncomputable def sl_first_zero_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < 8)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : (start <= i)) (PreH5 : (i <= 8)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH11 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  ((( &( "w" ) )) # UInt64 |-> (w))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "i" ) )) # UInt64 |-> (i))
  ** ((( &( "v" ) )) # UInt64 |-> (v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sl_first_zero_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : ((Z.rem v 256) ≠ (0 : Int))) (PreH2 : (i < 8)) (PreH3 : ((0 : Int) <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : ((0 : Int) <= w)) (PreH8 : (w <= 18446744073709551615)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 18446744073709551615)) (PreH11 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH12 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  ((( &( "w" ) )) # UInt64 |-> (w))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "i" ) )) # UInt64 |-> (i))
  ** ((( &( "v" ) )) # UInt64 |-> (v))
|--
  “ (256 ≠ (0 : Int)) ”

noncomputable def sl_first_zero_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : ((Z.rem v 256) ≠ (0 : Int))) (PreH2 : (i < 8)) (PreH3 : ((0 : Int) <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : ((0 : Int) <= w)) (PreH8 : (w <= 18446744073709551615)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 18446744073709551615)) (PreH11 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH12 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  ((( &( "w" ) )) # UInt64 |-> (w))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "i" ) )) # UInt64 |-> (i))
  ** ((( &( "v" ) )) # UInt64 |-> (v))
|--
  “ (256 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 256) ”

noncomputable def sl_first_zero_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : ((Z.rem v 256) ≠ (0 : Int))) (PreH2 : (i < 8)) (PreH3 : ((0 : Int) <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : ((0 : Int) <= w)) (PreH8 : (w <= 18446744073709551615)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 18446744073709551615)) (PreH11 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH12 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  ((( &( "w" ) )) # UInt64 |-> (w))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "i" ) )) # UInt64 |-> (i))
  ** ((( &( "v" ) )) # UInt64 |-> ((Z.quot v 256)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sl_first_zero_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i >= 8)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : (start <= i)) (PreH5 : (i <= 8)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH11 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  ((( &( "w" ) )) # UInt64 |-> (w))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "i" ) )) # UInt64 |-> (i))
  ** ((( &( "v" ) )) # UInt64 |-> (v))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def sl_first_zero_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w : Int) (start : Int) ,
forall (PreH1 : ((0 : Int) <= start)) (PreH2 : (start < 8)) (PreH3 : ((0 : Int) <= w)) (PreH4 : (w <= 18446744073709551615)) ,
  TT && emp 
|--
  “ ((0 : Int) <= start) ” &&
  “ (start < 8) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= start) ” &&
  “ ((0 : Int) <= w) ” &&
  “ (w <= 18446744073709551615) ” &&
  “ ((0 : Int) <= w) ” &&
  “ (w <= 18446744073709551615) ” &&
  “ (w = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) ((0 : Int)))) ”
  &&  emp
) ∨
(
forall (w : Int) (start : Int) ,
forall (PreH1 : ((0 : Int) <= start)) (PreH2 : (start < 8)) (PreH3 : ((0 : Int) <= w)) (PreH4 : (w <= 18446744073709551615)) ,
  TT && emp 
|--
  “ (w = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) ((0 : Int)))) ”
  &&  emp
)

noncomputable def sl_first_zero_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) ,
forall (PreH1 : ((0 : Int) <= start)) (PreH2 : (start < 8)) (PreH3 : ((0 : Int) <= w)) (PreH4 : (w <= 18446744073709551615)) ,
  (w = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) ((0 : Int))))

noncomputable def sl_first_zero_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < start)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= start)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) ,
  TT && emp 
|--
  “ ((0 : Int) <= start) ” &&
  “ (start < 8) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= start) ” &&
  “ ((0 : Int) <= w) ” &&
  “ (w <= 18446744073709551615) ” &&
  “ ((0 : Int) <= (Z.quot v 256)) ” &&
  “ ((Z.quot v 256) <= 18446744073709551615) ” &&
  “ ((Z.quot v 256) = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) ((i + 1)))) ”
  &&  emp
) ∨
(
forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < start)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= start)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) ,
  TT && emp 
|--
  “ ((Z.quot v 256) = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) ((i + 1)))) ” &&
  “ ((Z.quot v 256) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= (Z.quot v 256)) ”
  &&  emp
)

noncomputable def sl_first_zero_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < start)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= start)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) ,
  ((Z.quot v 256) = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) ((i + 1))))

noncomputable def sl_first_zero_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < start)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= start)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) ,
  ((Z.quot v 256) <= 18446744073709551615)

noncomputable def sl_first_zero_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < start)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= start)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) ,
  ((0 : Int) <= (Z.quot v 256))

noncomputable def sl_first_zero_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i >= start)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= start)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) ,
  TT && emp 
|--
  “ ((0 : Int) <= start) ” &&
  “ (start < 8) ” &&
  “ (start <= i) ” &&
  “ (i <= 8) ” &&
  “ ((0 : Int) <= w) ” &&
  “ (w <= 18446744073709551615) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 18446744073709551615) ” &&
  “ (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i))) ” &&
  “ forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int))) ”
  &&  emp
) ∨
(
forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i >= start)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= start)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) ,
  TT && emp 
|--
  “ forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int))) ”
  &&  emp
)

noncomputable def sl_first_zero_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i >= start)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= start)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) ,
  forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))

noncomputable def sl_first_zero_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : ((Z.rem v 256) ≠ (0 : Int))) (PreH2 : (i < 8)) (PreH3 : ((0 : Int) <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : ((0 : Int) <= w)) (PreH8 : (w <= 18446744073709551615)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 18446744073709551615)) (PreH11 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH12 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  TT && emp 
|--
  “ ((0 : Int) <= start) ” &&
  “ (start < 8) ” &&
  “ (start <= (i + 1)) ” &&
  “ ((i + 1) <= 8) ” &&
  “ ((0 : Int) <= w) ” &&
  “ (w <= 18446744073709551615) ” &&
  “ ((0 : Int) <= (Z.quot v 256)) ” &&
  “ ((Z.quot v 256) <= 18446744073709551615) ” &&
  “ ((Z.quot v 256) = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) ((i + 1)))) ” &&
  “ forall (j : Int), (((start <= j) ∧ (j < (i + 1))) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int))) ”
  &&  emp
) ∨
(
forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : ((Z.rem v 256) ≠ (0 : Int))) (PreH2 : (i < 8)) (PreH3 : ((0 : Int) <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : ((0 : Int) <= w)) (PreH8 : (w <= 18446744073709551615)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 18446744073709551615)) (PreH11 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH12 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  TT && emp 
|--
  “ forall (j : Int), (((start <= j) ∧ (j < (i + 1))) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int))) ” &&
  “ ((Z.quot v 256) = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) ((i + 1)))) ” &&
  “ ((Z.quot v 256) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= (Z.quot v 256)) ”
  &&  emp
)

noncomputable def sl_first_zero_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : ((Z.rem v 256) ≠ (0 : Int))) (PreH2 : (i < 8)) (PreH3 : ((0 : Int) <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : ((0 : Int) <= w)) (PreH8 : (w <= 18446744073709551615)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 18446744073709551615)) (PreH11 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH12 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  forall (j : Int), (((start <= j) ∧ (j < (i + 1))) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))

noncomputable def sl_first_zero_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : ((Z.rem v 256) ≠ (0 : Int))) (PreH2 : (i < 8)) (PreH3 : ((0 : Int) <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : ((0 : Int) <= w)) (PreH8 : (w <= 18446744073709551615)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 18446744073709551615)) (PreH11 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH12 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  ((Z.quot v 256) = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) ((i + 1))))

noncomputable def sl_first_zero_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : ((Z.rem v 256) ≠ (0 : Int))) (PreH2 : (i < 8)) (PreH3 : ((0 : Int) <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : ((0 : Int) <= w)) (PreH8 : (w <= 18446744073709551615)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 18446744073709551615)) (PreH11 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH12 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  ((Z.quot v 256) <= 18446744073709551615)

noncomputable def sl_first_zero_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : ((Z.rem v 256) ≠ (0 : Int))) (PreH2 : (i < 8)) (PreH3 : ((0 : Int) <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : ((0 : Int) <= w)) (PreH8 : (w <= 18446744073709551615)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 18446744073709551615)) (PreH11 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH12 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  ((0 : Int) <= (Z.quot v 256))

noncomputable def sl_first_zero_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i >= 8)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : (start <= i)) (PreH5 : (i <= 8)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH11 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  w start 8) ”
  &&  emp
) ∨
(
forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i >= 8)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : (start <= i)) (PreH5 : (i <= 8)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH11 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  w start 8) ”
  &&  emp
)

noncomputable def sl_first_zero_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i >= 8)) (PreH2 : ((0 : Int) <= start)) (PreH3 : (start < 8)) (PreH4 : (start <= i)) (PreH5 : (i <= 8)) (PreH6 : ((0 : Int) <= w)) (PreH7 : (w <= 18446744073709551615)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 18446744073709551615)) (PreH10 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH11 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  w start 8)

noncomputable def sl_first_zero_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : ((Z.rem v 256) = (0 : Int))) (PreH2 : (i < 8)) (PreH3 : ((0 : Int) <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : ((0 : Int) <= w)) (PreH8 : (w <= 18446744073709551615)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 18446744073709551615)) (PreH11 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH12 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  w start i) ”
  &&  emp
) ∨
(
forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : ((Z.rem v 256) = (0 : Int))) (PreH2 : (i < 8)) (PreH3 : ((0 : Int) <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : ((0 : Int) <= w)) (PreH8 : (w <= 18446744073709551615)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 18446744073709551615)) (PreH11 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH12 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  w start i) ”
  &&  emp
)

noncomputable def sl_first_zero_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (start : Int) (i : Int) (v : Int) ,
forall (PreH1 : ((Z.rem v 256) = (0 : Int))) (PreH2 : (i < 8)) (PreH3 : ((0 : Int) <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : ((0 : Int) <= w)) (PreH8 : (w <= 18446744073709551615)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 18446744073709551615)) (PreH11 : (v = ( SimpleC.stdlib.glibc.strlen_word_lib.sl_suffix  (w) (i)))) (PreH12 : forall (j : Int), (((start <= j) ∧ (j < i)) -> (( SimpleC.stdlib.glibc.strlen_word_lib.sl_byte  (w) (j)) ≠ (0 : Int)))) ,
  ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  w start i)

noncomputable def strlen_word_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) ,
forall (PreH1 : ((0 : Int) <= s)) (PreH2 : ((Z.rem s 8) = (0 : Int))) (PreH3 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH4 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) ,
  ((( &( "start" ) )) # UInt64 |->_)
  ** ((( &( "address" ) )) # UInt64 |-> ((unsigned_last_nbits (s) (64))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string  s capacity m)
|--
  “ (8 ≠ (0 : Int)) ”

noncomputable def strlen_word_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) ,
forall (PreH1 : ((0 : Int) <= s)) (PreH2 : ((Z.rem s 8) = (0 : Int))) (PreH3 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH4 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) ,
  ((( &( "start" ) )) # UInt64 |->_)
  ** ((( &( "address" ) )) # UInt64 |-> ((unsigned_last_nbits (s) (64))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string  s capacity m)
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def strlen_word_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) ,
forall (PreH1 : (address = s)) (PreH2 : (start = (0 : Int))) (PreH3 : ((0 : Int) <= s)) (PreH4 : ((Z.rem s 8) = (0 : Int))) (PreH5 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH6 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH7 : (s <= p)) (PreH8 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH9 : ((Z.rem p 8) = (0 : Int))) (PreH10 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  ((( &( "address" ) )) # UInt64 |-> (address))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strlen_word_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  retval start retval_2)) (PreH2 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval (m ++ ((0 : Int) :: tail)) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= 18446744073709551615)) (PreH5 : (address = s)) (PreH6 : (start = (0 : Int))) (PreH7 : ((0 : Int) <= s)) (PreH8 : ((Z.rem s 8) = (0 : Int))) (PreH9 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH10 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH11 : (s <= p)) (PreH12 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH13 : ((Z.rem p 8) = (0 : Int))) (PreH14 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  ((( &( "k" ) )) # UInt64 |-> (retval_2))
  ** (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
  ** ((( &( "w" ) )) # UInt64 |-> (retval))
  ** ((( &( "address" ) )) # UInt64 |-> (address))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def strlen_word_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= 8)) (PreH2 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  retval start retval_2)) (PreH3 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval (m ++ ((0 : Int) :: tail)) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 18446744073709551615)) (PreH6 : (address = s)) (PreH7 : (start = (0 : Int))) (PreH8 : ((0 : Int) <= s)) (PreH9 : ((Z.rem s 8) = (0 : Int))) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH14 : ((Z.rem p 8) = (0 : Int))) (PreH15 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  ((( &( "k" ) )) # UInt64 |-> (retval_2))
  ** (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
  ** ((( &( "w" ) )) # UInt64 |-> (retval))
  ** ((( &( "address" ) )) # UInt64 |-> (address))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def strlen_word_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= 8)) (PreH2 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  retval start retval_2)) (PreH3 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval (m ++ ((0 : Int) :: tail)) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 18446744073709551615)) (PreH6 : (address = s)) (PreH7 : (start = (0 : Int))) (PreH8 : ((0 : Int) <= s)) (PreH9 : ((Z.rem s 8) = (0 : Int))) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH14 : ((Z.rem p 8) = (0 : Int))) (PreH15 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  ((( &( "k" ) )) # UInt64 |-> (retval_2))
  ** (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
  ** ((( &( "w" ) )) # UInt64 |-> (retval))
  ** ((( &( "address" ) )) # UInt64 |-> (address))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "p" ) )) # UInt64 |-> ((unsigned_last_nbits ((p + 8)) (64))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strlen_word_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (capacity : Int) (m : (List Int)) (s : Int) ,
forall (PreH1 : ((0 : Int) <= s)) (PreH2 : ((Z.rem s 8) = (0 : Int))) (PreH3 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH4 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) ,
  ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string  s capacity m)
|--
  EX tail : (List Int),
  “ ((unsigned_last_nbits (s) (64)) = s) ” &&
  “ ((Z.rem (unsigned_last_nbits (s) (64)) 8) = (0 : Int)) ” &&
  “ ((0 : Int) <= s) ” &&
  “ ((Z.rem s 8) = (0 : Int)) ” &&
  “ ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity) ” &&
  “ (s <= (unsigned_last_nbits (((unsigned_last_nbits (s) (64)) - (Z.rem (unsigned_last_nbits (s) (64)) 8))) (64))) ” &&
  “ ((unsigned_last_nbits (((unsigned_last_nbits (s) (64)) - (Z.rem (unsigned_last_nbits (s) (64)) 8))) (64)) <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR)))) ” &&
  “ ((Z.rem (unsigned_last_nbits (((unsigned_last_nbits (s) (64)) - (Z.rem (unsigned_last_nbits (s) (64)) 8))) (64)) 8) = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m) ”
  &&  (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
) ∨
(
forall (capacity : Int) (m : (List Int)) (s : Int) ,
forall (PreH1 : ((0 : Int) <= s)) (PreH2 : ((Z.rem s 8) = (0 : Int))) (PreH3 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH4 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) ,
  ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string  s capacity m)
|--
  EX tail : (List Int),
  “ ((unsigned_last_nbits (s) (64)) = s) ” &&
  “ ((Z.rem (unsigned_last_nbits (s) (64)) 8) = (0 : Int)) ” &&
  “ ((0 : Int) <= s) ” &&
  “ ((Z.rem s 8) = (0 : Int)) ” &&
  “ ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity) ” &&
  “ (s <= (unsigned_last_nbits (((unsigned_last_nbits (s) (64)) - (Z.rem (unsigned_last_nbits (s) (64)) 8))) (64))) ” &&
  “ ((unsigned_last_nbits (((unsigned_last_nbits (s) (64)) - (Z.rem (unsigned_last_nbits (s) (64)) 8))) (64)) <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR)))) ” &&
  “ ((Z.rem (unsigned_last_nbits (((unsigned_last_nbits (s) (64)) - (Z.rem (unsigned_last_nbits (s) (64)) 8))) (64)) 8) = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m) ”
  &&  (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
)

noncomputable def strlen_word_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= 8)) (PreH2 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  retval start retval_2)) (PreH3 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval (m ++ ((0 : Int) :: tail)) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 18446744073709551615)) (PreH6 : (address = s)) (PreH7 : (start = (0 : Int))) (PreH8 : ((0 : Int) <= s)) (PreH9 : ((Z.rem s 8) = (0 : Int))) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH14 : ((Z.rem p 8) = (0 : Int))) (PreH15 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
|--
  EX tail_2 : (List Int),
  “ (address = s) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= s) ” &&
  “ ((Z.rem s 8) = (0 : Int)) ” &&
  “ ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity) ” &&
  “ (s <= (unsigned_last_nbits ((p + 8)) (64))) ” &&
  “ ((unsigned_last_nbits ((p + 8)) (64)) <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR)))) ” &&
  “ ((Z.rem (unsigned_last_nbits ((p + 8)) (64)) 8) = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m) ”
  &&  (ucharArray.full s capacity (m ++ ((0 : Int) :: tail_2)))
) ∨
(
forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= 8)) (PreH2 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  retval start retval_2)) (PreH3 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval (m ++ ((0 : Int) :: tail)) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 18446744073709551615)) (PreH6 : (address = s)) (PreH7 : (start = (0 : Int))) (PreH8 : ((0 : Int) <= s)) (PreH9 : ((Z.rem s 8) = (0 : Int))) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH14 : ((Z.rem p 8) = (0 : Int))) (PreH15 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  TT && emp 
|--
  “ ((Z.rem (unsigned_last_nbits ((p + 8)) (64)) 8) = (0 : Int)) ” &&
  “ ((unsigned_last_nbits ((p + 8)) (64)) <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR)))) ” &&
  “ (s <= (unsigned_last_nbits ((p + 8)) (64))) ”
  &&  emp
)

noncomputable def strlen_word_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= 8)) (PreH2 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  retval start retval_2)) (PreH3 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval (m ++ ((0 : Int) :: tail)) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 18446744073709551615)) (PreH6 : (address = s)) (PreH7 : (start = (0 : Int))) (PreH8 : ((0 : Int) <= s)) (PreH9 : ((Z.rem s 8) = (0 : Int))) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH14 : ((Z.rem p 8) = (0 : Int))) (PreH15 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  ((Z.rem (unsigned_last_nbits ((p + 8)) (64)) 8) = (0 : Int))

noncomputable def strlen_word_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= 8)) (PreH2 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  retval start retval_2)) (PreH3 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval (m ++ ((0 : Int) :: tail)) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 18446744073709551615)) (PreH6 : (address = s)) (PreH7 : (start = (0 : Int))) (PreH8 : ((0 : Int) <= s)) (PreH9 : ((Z.rem s 8) = (0 : Int))) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH14 : ((Z.rem p 8) = (0 : Int))) (PreH15 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  ((unsigned_last_nbits ((p + 8)) (64)) <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))

noncomputable def strlen_word_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= 8)) (PreH2 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  retval start retval_2)) (PreH3 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval (m ++ ((0 : Int) :: tail)) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 18446744073709551615)) (PreH6 : (address = s)) (PreH7 : (start = (0 : Int))) (PreH8 : ((0 : Int) <= s)) (PreH9 : ((Z.rem s 8) = (0 : Int))) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH14 : ((Z.rem p 8) = (0 : Int))) (PreH15 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  (s <= (unsigned_last_nbits ((p + 8)) (64)))

noncomputable def strlen_word_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < 8)) (PreH2 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  retval start retval_2)) (PreH3 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval (m ++ ((0 : Int) :: tail)) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 18446744073709551615)) (PreH6 : (address = s)) (PreH7 : (start = (0 : Int))) (PreH8 : ((0 : Int) <= s)) (PreH9 : ((Z.rem s 8) = (0 : Int))) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH14 : ((Z.rem p 8) = (0 : Int))) (PreH15 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits ((p + retval_2)) (64)) - address)) (64)) = ((@Zlength Int) (m))) ”
  &&  ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string  s capacity m)
) ∨
(
forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < 8)) (PreH2 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  retval start retval_2)) (PreH3 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval (m ++ ((0 : Int) :: tail)) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 18446744073709551615)) (PreH6 : (address = s)) (PreH7 : (start = (0 : Int))) (PreH8 : ((0 : Int) <= s)) (PreH9 : ((Z.rem s 8) = (0 : Int))) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH14 : ((Z.rem p 8) = (0 : Int))) (PreH15 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits ((p + retval_2)) (64)) - s)) (64)) = ((@Zlength Int) (m))) ”
  &&  ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string  s capacity m)
)

noncomputable def strlen_word_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < 8)) (PreH2 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  retval start retval_2)) (PreH3 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval (m ++ ((0 : Int) :: tail)) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 18446744073709551615)) (PreH6 : (address = s)) (PreH7 : (start = (0 : Int))) (PreH8 : ((0 : Int) <= s)) (PreH9 : ((Z.rem s 8) = (0 : Int))) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH14 : ((Z.rem p 8) = (0 : Int))) (PreH15 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits ((p + retval_2)) (64)) - s)) (64)) = ((@Zlength Int) (m))) ”

noncomputable def strlen_word_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < 8)) (PreH2 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  retval start retval_2)) (PreH3 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval (m ++ ((0 : Int) :: tail)) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 18446744073709551615)) (PreH6 : (address = s)) (PreH7 : (start = (0 : Int))) (PreH8 : ((0 : Int) <= s)) (PreH9 : ((Z.rem s 8) = (0 : Int))) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH14 : ((Z.rem p 8) = (0 : Int))) (PreH15 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
|--
  ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string  s capacity m)

noncomputable def strlen_word_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) ,
forall (PreH1 : (address = s)) (PreH2 : (start = (0 : Int))) (PreH3 : ((0 : Int) <= s)) (PreH4 : ((Z.rem s 8) = (0 : Int))) (PreH5 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH6 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH7 : (s <= p)) (PreH8 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH9 : ((Z.rem p 8) = (0 : Int))) (PreH10 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  ((( &( "w" ) )) # UInt64 |->_)
  ** ((( &( "address" ) )) # UInt64 |-> (address))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
|--
  “ ((Z.rem ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) 8) = (0 : Int)) ” &&
  “ ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) + 8) <= (s + capacity)) ” &&
  “ (s <= ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p))) ”
) ∨
(
forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) ,
forall (PreH1 : (p <= 18446744073709551615)) (PreH2 : (start <= 18446744073709551615)) (PreH3 : (address <= 18446744073709551615)) (PreH4 : (p >= (0 : Int))) (PreH5 : (start >= (0 : Int))) (PreH6 : (address >= (0 : Int))) (PreH7 : (address = s)) (PreH8 : (start = (0 : Int))) (PreH9 : ((0 : Int) <= s)) (PreH10 : ((Z.rem s 8) = (0 : Int))) (PreH11 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH12 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH13 : (s <= p)) (PreH14 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH15 : ((Z.rem p 8) = (0 : Int))) (PreH16 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  ((( &( "w" ) )) # UInt64 |->_)
  ** ((( &( "address" ) )) # UInt64 |-> (address))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
|--
  “ (s <= ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p))) ” &&
  “ ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) + 8) <= (s + capacity)) ” &&
  “ ((Z.rem ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) 8) = (0 : Int)) ”
)

noncomputable def strlen_word_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) ,
forall (PreH1 : (p <= 18446744073709551615)) (PreH2 : (start <= 18446744073709551615)) (PreH3 : (address <= 18446744073709551615)) (PreH4 : (p >= (0 : Int))) (PreH5 : (start >= (0 : Int))) (PreH6 : (address >= (0 : Int))) (PreH7 : (address = s)) (PreH8 : (start = (0 : Int))) (PreH9 : ((0 : Int) <= s)) (PreH10 : ((Z.rem s 8) = (0 : Int))) (PreH11 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH12 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH13 : (s <= p)) (PreH14 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH15 : ((Z.rem p 8) = (0 : Int))) (PreH16 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  ((( &( "w" ) )) # UInt64 |->_)
  ** ((( &( "address" ) )) # UInt64 |-> (address))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
|--
  “ (s <= ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p))) ”

noncomputable def strlen_word_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) ,
forall (PreH1 : (p <= 18446744073709551615)) (PreH2 : (start <= 18446744073709551615)) (PreH3 : (address <= 18446744073709551615)) (PreH4 : (p >= (0 : Int))) (PreH5 : (start >= (0 : Int))) (PreH6 : (address >= (0 : Int))) (PreH7 : (address = s)) (PreH8 : (start = (0 : Int))) (PreH9 : ((0 : Int) <= s)) (PreH10 : ((Z.rem s 8) = (0 : Int))) (PreH11 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH12 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH13 : (s <= p)) (PreH14 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH15 : ((Z.rem p 8) = (0 : Int))) (PreH16 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  ((( &( "w" ) )) # UInt64 |->_)
  ** ((( &( "address" ) )) # UInt64 |-> (address))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
|--
  “ ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) + 8) <= (s + capacity)) ”

noncomputable def strlen_word_partial_solve_wit_1_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) ,
forall (PreH1 : (p <= 18446744073709551615)) (PreH2 : (start <= 18446744073709551615)) (PreH3 : (address <= 18446744073709551615)) (PreH4 : (p >= (0 : Int))) (PreH5 : (start >= (0 : Int))) (PreH6 : (address >= (0 : Int))) (PreH7 : (address = s)) (PreH8 : (start = (0 : Int))) (PreH9 : ((0 : Int) <= s)) (PreH10 : ((Z.rem s 8) = (0 : Int))) (PreH11 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH12 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH13 : (s <= p)) (PreH14 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH15 : ((Z.rem p 8) = (0 : Int))) (PreH16 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  ((( &( "w" ) )) # UInt64 |->_)
  ** ((( &( "address" ) )) # UInt64 |-> (address))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "start" ) )) # UInt64 |-> (start))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
|--
  “ ((Z.rem ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) 8) = (0 : Int)) ”

noncomputable def strlen_word_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) ,
forall (PreH1 : (address = s)) (PreH2 : (start = (0 : Int))) (PreH3 : ((0 : Int) <= s)) (PreH4 : ((Z.rem s 8) = (0 : Int))) (PreH5 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH6 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH7 : (s <= p)) (PreH8 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH9 : ((Z.rem p 8) = (0 : Int))) (PreH10 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
|--
  “ ((0 : Int) <= s) ” &&
  “ (s <= ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p))) ” &&
  “ ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) + 8) <= (s + capacity)) ” &&
  “ ((s + capacity) <= 18446744073709551615) ” &&
  “ ((Z.rem ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) 8) = (0 : Int)) ” &&
  “ (address = s) ” &&
  “ (start = (0 : Int)) ” &&
  “ ((0 : Int) <= s) ” &&
  “ ((Z.rem s 8) = (0 : Int)) ” &&
  “ ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity) ” &&
  “ (s <= p) ” &&
  “ (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR)))) ” &&
  “ ((Z.rem p 8) = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m) ”
  &&  (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))

noncomputable def strlen_word_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  strlen_word_partial_solve_wit_1_pure (programVariables := programVariables) -> strlen_word_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def strlen_word_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (capacity : Int) (m : (List Int)) (s : Int) (tail : (List Int)) (address : Int) (start : Int) (p : Int) (retval : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval (m ++ ((0 : Int) :: tail)) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 18446744073709551615)) (PreH4 : (address = s)) (PreH5 : (start = (0 : Int))) (PreH6 : ((0 : Int) <= s)) (PreH7 : ((Z.rem s 8) = (0 : Int))) (PreH8 : ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615)) (PreH9 : ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity)) (PreH10 : (s <= p)) (PreH11 : (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR))))) (PreH12 : ((Z.rem p 8) = (0 : Int))) (PreH13 : ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m)) ,
  (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))
|--
  “ ((0 : Int) <= start) ” &&
  “ (start < 8) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval (m ++ ((0 : Int) :: tail)) (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 18446744073709551615) ” &&
  “ (address = s) ” &&
  “ (start = (0 : Int)) ” &&
  “ ((0 : Int) <= s) ” &&
  “ ((Z.rem s 8) = (0 : Int)) ” &&
  “ ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity) ” &&
  “ (s <= p) ” &&
  “ (p <= (s + (((@Zlength Int) (m)) * sizeof(UCHAR)))) ” &&
  “ ((Z.rem p 8) = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian.valid_string  m) ”
  &&  (ucharArray.full s capacity (m ++ ((0 : Int) :: tail)))

noncomputable def strlen_word_capacity_spec_entail_exact_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : (List Int)) (s : Int) ,
  (“ ((0 : Int) <= s) ” &&
  “ ((Z.rem s 8) = (0 : Int)) ” &&
  “ ((s + ((((@Zlength Int) (m)) + 1) * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= (((@Zlength Int) (m)) + 1)) ”
  &&  ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string_exact  s m))
|--
  EX capacity : Int,
  EX m_2 : (List Int),
  (“ ((0 : Int) <= s) ” &&
  “ ((Z.rem s 8) = (0 : Int)) ” &&
  “ ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((8 * ((Z.quot ((@Zlength Int) (m_2)) 8) + 1)) <= capacity) ”
  &&  ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string  s capacity m_2))
  **
  (ALL retval : Int,
  (“ (retval = ((@Zlength Int) (m_2))) ”
  &&  ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string  s capacity m_2))
  -*
  (“ (retval = ((@Zlength Int) (m))) ”
  &&  ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string_exact  s m)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_sl_first_zero_safety_wit_1 : sl_first_zero_safety_wit_1 (programVariables := programVariables)
  proof_of_sl_first_zero_safety_wit_2 : sl_first_zero_safety_wit_2 (programVariables := programVariables)
  proof_of_sl_first_zero_safety_wit_3 : sl_first_zero_safety_wit_3 (programVariables := programVariables)
  proof_of_sl_first_zero_safety_wit_4 : sl_first_zero_safety_wit_4 (programVariables := programVariables)
  proof_of_sl_first_zero_safety_wit_5 : sl_first_zero_safety_wit_5 (programVariables := programVariables)
  proof_of_sl_first_zero_safety_wit_6 : sl_first_zero_safety_wit_6 (programVariables := programVariables)
  proof_of_sl_first_zero_safety_wit_7 : sl_first_zero_safety_wit_7 (programVariables := programVariables)
  proof_of_sl_first_zero_safety_wit_8 : sl_first_zero_safety_wit_8 (programVariables := programVariables)
  proof_of_sl_first_zero_safety_wit_9 : sl_first_zero_safety_wit_9 (programVariables := programVariables)
  proof_of_sl_first_zero_safety_wit_10 : sl_first_zero_safety_wit_10 (programVariables := programVariables)
  proof_of_sl_first_zero_safety_wit_11 : sl_first_zero_safety_wit_11 (programVariables := programVariables)
  proof_of_sl_first_zero_safety_wit_12 : sl_first_zero_safety_wit_12 (programVariables := programVariables)
  proof_of_strlen_word_safety_wit_1 : strlen_word_safety_wit_1 (programVariables := programVariables)
  proof_of_strlen_word_safety_wit_2 : strlen_word_safety_wit_2 (programVariables := programVariables)
  proof_of_strlen_word_safety_wit_3 : strlen_word_safety_wit_3 (programVariables := programVariables)
  proof_of_strlen_word_safety_wit_4 : strlen_word_safety_wit_4 (programVariables := programVariables)
  proof_of_strlen_word_safety_wit_5 : strlen_word_safety_wit_5 (programVariables := programVariables)
  proof_of_strlen_word_safety_wit_6 : strlen_word_safety_wit_6 (programVariables := programVariables)
  proof_of_strlen_word_partial_solve_wit_1 : strlen_word_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_strlen_word_partial_solve_wit_2 : strlen_word_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_sl_load_word_entail_wit_1 : sl_load_word_entail_wit_1 (programVariables := programVariables)
  proof_of_sl_load_word_return_wit_1 : sl_load_word_return_wit_1 (programVariables := programVariables)
  proof_of_sl_first_zero_entail_wit_1 : sl_first_zero_entail_wit_1 (programVariables := programVariables)
  proof_of_sl_first_zero_entail_wit_2 : sl_first_zero_entail_wit_2 (programVariables := programVariables)
  proof_of_sl_first_zero_entail_wit_3 : sl_first_zero_entail_wit_3 (programVariables := programVariables)
  proof_of_sl_first_zero_entail_wit_4 : sl_first_zero_entail_wit_4 (programVariables := programVariables)
  proof_of_sl_first_zero_return_wit_1 : sl_first_zero_return_wit_1 (programVariables := programVariables)
  proof_of_sl_first_zero_return_wit_2 : sl_first_zero_return_wit_2 (programVariables := programVariables)
  proof_of_strlen_word_entail_wit_1 : strlen_word_entail_wit_1 (programVariables := programVariables)
  proof_of_strlen_word_entail_wit_2 : strlen_word_entail_wit_2 (programVariables := programVariables)
  proof_of_strlen_word_return_wit_1 : strlen_word_return_wit_1 (programVariables := programVariables)
  proof_of_strlen_word_partial_solve_wit_1_pure : strlen_word_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_strlen_word_capacity_spec_entail_exact_spec : strlen_word_capacity_spec_entail_exact_spec (programVariables := programVariables)

end SimpleC.stdlib.glibc.strlen_word_goal
