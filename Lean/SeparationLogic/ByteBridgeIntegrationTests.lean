import SimpleC.SL.ScalarByteBridge
import SimpleC.SL.ArrayUndefByteBridge
import Lean.PrivateName
import Lean.Util.CollectAxioms

set_option autoImplicit false
namespace ByteBridgeIntegrationTests
open SimpleC.SL.ArrayLib.ArrayLibSig
open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.StoreAux
open Unifysl.LogicGenerator.demo932

variable (R : SeparationLogicSig)

section Arch32
variable (D : DerivedPredSig Arch32 LittleEndian R)
variable (S : StoreLibSig Arch32 LittleEndian R D)

theorem ptr32_two_to_bytes (p : Int) :
    R.derivable1 ((PtrArray Arch32 LittleEndian R D S).undef_full p 2)
      ((UCharArray Arch32 LittleEndian R D S).undef_full p 8) := by
  exact (PtrArray Arch32 LittleEndian R D S).undef_full_to_uchar_full
    (fun q => union_undef_ptr_to_uchar_full Arch32 LittleEndian R D S q) p 2 (by decide)

theorem bytes_to_ptr32_two (p : Int) (hp : Arch32.aligned 4 p) :
    R.derivable1 ((UCharArray Arch32 LittleEndian R D S).undef_full p 8)
      ((PtrArray Arch32 LittleEndian R D S).undef_full p 2) := by
  exact (PtrArray Arch32 LittleEndian R D S).uchar_full_to_undef_full
    4 (by decide) (by rfl)
    (fun q hq => union_uchar_full_to_undef_ptr Arch32 LittleEndian R D S q hq)
    p 2 (by decide) hp
end Arch32

section Arch64
variable (D : DerivedPredSig Arch64 LittleEndian R)
variable (S : StoreLibSig Arch64 LittleEndian R D)

theorem ptr64_two_to_bytes (p : Int) :
    R.derivable1 ((PtrArray Arch64 LittleEndian R D S).undef_full p 2)
      ((UCharArray Arch64 LittleEndian R D S).undef_full p 16) := by
  exact (PtrArray Arch64 LittleEndian R D S).undef_full_to_uchar_full
    (fun q => union_undef_ptr_to_uchar_full Arch64 LittleEndian R D S q) p 2 (by decide)

theorem bytes_to_ptr64_two (p : Int) (hp : Arch64.aligned 8 p) :
    R.derivable1 ((UCharArray Arch64 LittleEndian R D S).undef_full p 16)
      ((PtrArray Arch64 LittleEndian R D S).undef_full p 2) := by
  exact (PtrArray Arch64 LittleEndian R D S).uchar_full_to_undef_full
    8 (by decide) (by rfl)
    (fun q hq => union_uchar_full_to_undef_ptr Arch64 LittleEndian R D S q hq)
    p 2 (by decide) hp
end Arch64

end ByteBridgeIntegrationTests
open Lean Elab Command in
run_cmd do
  let expected : Array Name := #[
    `ByteBridgeIntegrationTests.ptr32_two_to_bytes,
    `ByteBridgeIntegrationTests.bytes_to_ptr32_two,
    `ByteBridgeIntegrationTests.ptr64_two_to_bytes,
    `ByteBridgeIntegrationTests.bytes_to_ptr64_two]
  let env ← getEnv
  for name in expected do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing byte bridge integration theorem: {name}"
  let mut count := 0
  for (name, info) in env.constants.toList do
    if (`ByteBridgeIntegrationTests).isPrefixOf (privateToUserName name) then
      count := count + 1
      match info with
      | .axiomInfo _ => throwError "byte bridge integration axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless count ≥ 4 do
    throwError "byte bridge integration audit has only {count} declarations"
  logInfo m!"Byte bridge integration: Arch32/64 two-pointer arrays; {count} declarations audited"
