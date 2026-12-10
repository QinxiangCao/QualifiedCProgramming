import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P045_569A_music_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P045_569A_music_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P045_569A_music_lib
open scoped SimpleC SimpleC.SL.SAC CoqZ

local instance : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

private noncomputable abbrev charArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray
private noncomputable abbrev charArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray2
private noncomputable abbrev charArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray3
private noncomputable abbrev charPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharPtrArray2
private noncomputable abbrev ucharArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray
private noncomputable abbrev ucharArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray2
private noncomputable abbrev ucharArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray3
private noncomputable abbrev ucharPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharPtrArray2
private noncomputable abbrev shortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray
private noncomputable abbrev shortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray2
private noncomputable abbrev shortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray3
private noncomputable abbrev shortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortPtrArray2
private noncomputable abbrev ushortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray
private noncomputable abbrev ushortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray2
private noncomputable abbrev ushortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray3
private noncomputable abbrev ushortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortPtrArray2
private noncomputable abbrev intArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray
private noncomputable abbrev intArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray2
private noncomputable abbrev intArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray3
private noncomputable abbrev intPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntPtrArray2
private noncomputable abbrev uintArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray
private noncomputable abbrev uintArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray2
private noncomputable abbrev uintArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray3
private noncomputable abbrev uintPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntPtrArray2
private noncomputable abbrev int64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array
private noncomputable abbrev int64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array2
private noncomputable abbrev int64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array3
private noncomputable abbrev int64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64PtrArray2
private noncomputable abbrev uint64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array
private noncomputable abbrev uint64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array2
private noncomputable abbrev uint64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array3
private noncomputable abbrev uint64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64PtrArray2
private noncomputable abbrev boolArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray
private noncomputable abbrev boolArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray2
private noncomputable abbrev boolArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray3
private noncomputable abbrev int128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array
private noncomputable abbrev int128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array2
private noncomputable abbrev int128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array3
private noncomputable abbrev uint128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array
private noncomputable abbrev uint128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array2
private noncomputable abbrev uint128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array3
private noncomputable abbrev floatArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray
private noncomputable abbrev floatArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray2
private noncomputable abbrev floatArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray3
private noncomputable abbrev doubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray
private noncomputable abbrev doubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray2
private noncomputable abbrev doubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray3
private noncomputable abbrev longDoubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray
private noncomputable abbrev longDoubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray3
private noncomputable abbrev ptrArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray
private noncomputable abbrev ptrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray2
private noncomputable abbrev ptrArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray3
private noncomputable abbrev ptrPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrPtrArray2
private noncomputable abbrev store_string := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_string

private noncomputable abbrev store_stringLit := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_stringLit

noncomputable def solver_safety_wit_1 : Prop :=
  forall (t : Int) (s : Int) (q : Int) ,
forall (PreH1 : (2 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (1 <= s)) (PreH4 : (s < t)) (PreH5 : (t <= 100000)) ,
  ((( &( "starts" ) )) # Int |->_)
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "q" ) )) # Int64 |-> (q))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (t : Int) (s : Int) (q : Int) (s_2 : Int) (starts : Int) ,
forall (PreH1 : (s_2 < t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1) * q))) (PreH9 : ((0 : Int) <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2)) ,
  ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "s" ) )) # Int64 |-> (s_2))
  ** ((( &( "starts" ) )) # Int |-> (starts))
|--
  “ ((s_2 * q) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s_2 * q)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (t : Int) (s : Int) (q : Int) (s_2 : Int) (starts : Int) ,
forall (PreH1 : (s_2 < t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1) * q))) (PreH9 : ((0 : Int) <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2)) ,
  ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "s" ) )) # Int64 |-> ((s_2 * q)))
  ** ((( &( "starts" ) )) # Int |-> (starts))
|--
  “ ((starts + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (starts + 1)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (t : Int) (s : Int) (q : Int) (s_2 : Int) (starts : Int) ,
forall (PreH1 : (s_2 < t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1) * q))) (PreH9 : ((0 : Int) <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2)) ,
  ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "s" ) )) # Int64 |-> ((s_2 * q)))
  ** ((( &( "starts" ) )) # Int |-> (starts))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (t : Int) (s : Int) (q : Int) ,
forall (PreH1 : (2 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (1 <= s)) (PreH4 : (s < t)) (PreH5 : (t <= 100000)) ,
  TT && emp 
|--
  “ (2 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (1 <= s) ” &&
  “ (s < t) ” &&
  “ (t <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= ((t - 1) * q)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < s) ” &&
  “ (MusicLoopInvariant t s q (0 : Int) s) ”
  &&  emp
) ∨
(
forall (t : Int) (s : Int) (q : Int) ,
forall (PreH1 : (2 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (1 <= s)) (PreH4 : (s < t)) (PreH5 : (t <= 100000)) ,
  TT && emp 
|--
  “ (MusicLoopInvariant t s q (0 : Int) s) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (t : Int) (s : Int) (q : Int) ,
forall (PreH1 : (2 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (1 <= s)) (PreH4 : (s < t)) (PreH5 : (t <= 100000)) ,
  (MusicLoopInvariant t s q (0 : Int) s)

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (t : Int) (s : Int) (q : Int) (s_2 : Int) (starts : Int) ,
forall (PreH1 : (s_2 < t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1) * q))) (PreH9 : ((0 : Int) <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2)) ,
  TT && emp 
|--
  “ (2 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (1 <= s) ” &&
  “ (s < t) ” &&
  “ (t <= 100000) ” &&
  “ (1 <= (s_2 * q)) ” &&
  “ ((s_2 * q) <= ((t - 1) * q)) ” &&
  “ ((0 : Int) <= (starts + 1)) ” &&
  “ ((starts + 1) < (s_2 * q)) ” &&
  “ (MusicLoopInvariant t s q (starts + 1) (s_2 * q)) ”
  &&  emp
) ∨
(
forall (t : Int) (s : Int) (q : Int) (s_2 : Int) (starts : Int) ,
forall (PreH1 : (s_2 < t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1) * q))) (PreH9 : ((0 : Int) <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2)) ,
  TT && emp 
|--
  “ (MusicLoopInvariant t s q (starts + 1) (s_2 * q)) ” &&
  “ ((s_2 * q) <= ((t - 1) * q)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (t : Int) (s : Int) (q : Int) (s_2 : Int) (starts : Int) ,
forall (PreH1 : (s_2 < t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1) * q))) (PreH9 : ((0 : Int) <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2)) ,
  (MusicLoopInvariant t s q (starts + 1) (s_2 * q))

noncomputable def solver_entail_wit_2_split_goal_2 : Prop :=
  forall (t : Int) (s : Int) (q : Int) (s_2 : Int) (starts : Int) ,
forall (PreH1 : (s_2 < t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1) * q))) (PreH9 : ((0 : Int) <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2)) ,
  ((s_2 * q) <= ((t - 1) * q))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (t : Int) (s : Int) (q : Int) (s_2 : Int) (starts : Int) ,
forall (PreH1 : (s_2 >= t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1) * q))) (PreH9 : ((0 : Int) <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P045_569A_music_lib.Spec  t s q starts) ”
  &&  emp
) ∨
(
forall (t : Int) (s : Int) (q : Int) (s_2 : Int) (starts : Int) ,
forall (PreH1 : (s_2 >= t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1) * q))) (PreH9 : ((0 : Int) <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P045_569A_music_lib.Spec  t s q starts) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (t : Int) (s : Int) (q : Int) (s_2 : Int) (starts : Int) ,
forall (PreH1 : (s_2 >= t)) (PreH2 : (2 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (1 <= s)) (PreH5 : (s < t)) (PreH6 : (t <= 100000)) (PreH7 : (1 <= s_2)) (PreH8 : (s_2 <= ((t - 1) * q))) (PreH9 : ((0 : Int) <= starts)) (PreH10 : (starts < s_2)) (PreH11 : (MusicLoopInvariant t s q starts s_2)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P045_569A_music_lib.Spec  t s q starts)


structure VC_Correct : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1
  proof_of_solver_safety_wit_2 : solver_safety_wit_2
  proof_of_solver_safety_wit_3 : solver_safety_wit_3
  proof_of_solver_safety_wit_4 : solver_safety_wit_4
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P045_569A_music_goal
