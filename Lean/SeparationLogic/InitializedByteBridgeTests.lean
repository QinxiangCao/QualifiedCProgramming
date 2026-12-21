import SimpleC.SL.SeparationLogic
import Lean.Util.CollectAxioms

open SimpleC.SL.CArch SimpleC.SL.CommonAssertion SimpleC.SL.SeparationLogic
open SimpleC.SL.CommonAssertion.DerivedPredSig

namespace InitializedByteBridgeTests

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

example (p : Int) (ha : Arch32.aligned 4 p) : naive_C_Rules.derivable1
    (naive_C_Rules.UCharArray.full p 4 [0, 0, 0, 0])
    (naive_C_Rules.store_int p 0) := by
  change naive_C_Rules.derivable1 _
    (store_int Arch32 BigEndian naive_C_Rules.toSeparationLogicSig p 0)
  rw [store_int_integer]
  exact naive_C_Rules.uchar_full_to_store_integer 4 4 p #v[0, 0, 0, 0] 0
    (by decide) ha
    (by change BigEndian.merge_n_bytes 4 #v[0, 0, 0, 0] 0; unfold BigEndian.merge_n_bytes; decide)
    (by unfold valid_signed_value; decide)

example (p : Int) (ha : Arch64.aligned 4 p) : Snaive_C_Rules64.derivable1
    (Snaive_C_Rules64.UCharArray.full p 8 [0, 0, 0, 0, 0, 0, 0, 0])
    (Snaive_C_Rules64.store_int64 p 0) := by
  change Snaive_C_Rules64.derivable1 _
    (store_int64 Arch64 LittleEndian Snaive_C_Rules64.toSeparationLogicSig p 0)
  rw [store_int64_integer]
  exact Snaive_C_Rules64.uchar_full_to_store_integer 8 4 p #v[0, 0, 0, 0, 0, 0, 0, 0] 0
    (by decide) ha
    (by change LittleEndian.merge_n_bytes 8 #v[0, 0, 0, 0, 0, 0, 0, 0] 0; unfold LittleEndian.merge_n_bytes; decide)
    (by unfold valid_signed_value; decide)

run_cmd do
  let names := #[
    ``SimpleC.SL.ArrayLib.ArrayLibSig.uchar_indexed_seg_bytes,
    ``SimpleC.SL.ArrayLib.ArrayLibSig.uchar_full_bytes,
    ``SimpleC.SL.ArrayLib.ArrayLibSig.uchar_full_to_store_integer,
    ``SimpleC.SL.ArrayLib.ArrayLibSig.uchar_full_to_store_uinteger,
    ``store_int_integer, ``store_int64_integer]
  for name in names do
    for axiomName in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
  Lean.logInfo "Initialized byte bridge: generic width/endian signed+unsigned contracts and 32/64-bit zero-byte regressions audited"

end InitializedByteBridgeTests
