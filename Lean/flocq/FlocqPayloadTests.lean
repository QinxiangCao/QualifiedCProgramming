import Flocq.IEEE754.Binary
import Flocq.Compatibility.IEEEReal
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace FlocqPayloadTests

open Coq.Numbers.BinNums Coq.Floats.SpecFloat
open Flocq.IEEE754 Flocq.IEEE754.Binary
open Flocq.Core.FLX Flocq.Core.Zaux Flocq.Core.Raux Flocq.Core.Defs Flocq.Core.Generic_fmt

example : (Int → positive → Bool) := nan_pl
example (p e : Int) : (full_float → Bool) := valid_binary p e
example (p e : Int) : (binary_float p e → BinarySingleNaN.binary_float p e) := B2BSN p e
example (p e : Int) : (x : full_float) → valid_binary p e x = true → binary_float p e := FF2B p e
example (p e : Int) : (x : BinarySingleNaN.binary_float p e) →
    BinarySingleNaN.is_nan x = false → binary_float p e := BSN2B' p e

def positiveZero : binary_float 24 128 := @Binary.B754_zero 24 128 false
def negativeZero : binary_float 24 128 := @Binary.B754_zero 24 128 true
def payloadNaN : binary_float 24 128 := @Binary.B754_nan 24 128 true 17 (by decide +kernel)
def one : binary_float 24 128 := @Binary.B754_finite 24 128 false 8388608 (-23) (by decide +kernel)

def view {p e : Int} : binary_float p e → (Bool × Int)
  | Binary.B754_zero s => (s, 0)
  | Binary.B754_infinity s => (s, -1)
  | Binary.B754_nan s p _ => (s, p.toInt)
  | Binary.B754_finite s m _ _ => (s, m.toInt)

example : view payloadNaN = (true, 17) := rfl
example : view one = (false, 8388608) := rfl
example : positiveZero ≠ negativeZero := by decide +kernel
example (p e : Int) (x : binary_float p e) : view x = view x := by
  cases x with
  | B754_zero | B754_infinity | B754_nan | B754_finite => rfl

example {T : Sort u} (p e : Int) (fz fi : Bool → T) (fn : Bool → positive → T)
    (ff : Bool → positive → Int → T) (x : full_float) (h : valid_binary p e x = true) :
    (match FF2B p e x h with
      | .B754_zero s => fz s | .B754_infinity s => fi s
      | .B754_nan s m _ => fn s m | .B754_finite s m ex _ => ff s m ex) =
    (match x with
      | .F754_zero s => fz s | .F754_infinity s => fi s
      | .F754_nan s m => fn s m | .F754_finite s m ex => ff s m ex) :=
  match_FF2B p e fz fi fn ff x h

example : True := by
  fail_if_success have invalid : binary_float 24 128 := Binary.B754_nan false 8388608 (by decide +kernel)
  fail_if_success have invalid : binary_float 24 128 := Binary.B754_finite false 1 0 (by decide +kernel)
  trivial

example (p e : Int) (hp : Prec_gt_0 p) (he : Prec_lt_emax p e)
    (md : mode) (m ex : Int) (s : Bool) :
    B2BSN p e (Binary.binary_normalize p e hp he md m ex s) =
      BinarySingleNaN.binary_normalize p e hp he md m ex s :=
  B2BSN_BSN2B' p e _ _

example : B2FF 3 4 (Binary.binary_normalize 3 4 ⟨by decide⟩ ⟨by decide⟩ mode_NE 9 0 false) =
    F754_finite false 4 1 := by decide +kernel
example : B2FF 3 4 (Binary.binary_normalize 3 4 ⟨by decide⟩ ⟨by decide⟩ mode_DN 15 0 false) =
    F754_finite false 7 1 := by decide +kernel
example : B2FF 1 2 (Binary.binary_normalize 1 2 ⟨by decide⟩ ⟨by decide⟩ mode_NE 0 0 true) =
    F754_zero true := by decide +kernel

example (f : Int → Int) (md : mode) (x : Real) :
    Flocq.Core.Generic_fmt.round radix2 f (round_mode md) x =
      Flocq.Compatibility.IEEEReal.implementation_round f md x :=
  Flocq.Compatibility.IEEEReal.source_round_eq_implementation f md x

#print axioms Binary.binary_normalize
#print axioms Binary.binary_normalize_correct
#print axioms Binary.Bmult
#print axioms Binary.Bdiv
#print axioms Flocq.Compatibility.IEEEReal.source_round_eq_implementation

open Lean Elab Command in
run_cmd do
  let names := #[``Binary.binary_float, ``Binary.FF2B, ``Binary.BSN2B, ``Binary.BSN2B',
    ``Binary.Bplus, ``Binary.Bminus, ``Binary.Bmult, ``Binary.Bdiv,
    ``Binary.binary_normalize, ``Binary.binary_round_correct, ``Binary.binary_normalize_correct,
    ``Flocq.Compatibility.IEEEReal.source_round_eq_implementation]
  for name in names do
    for ax in (← liftCoreM (collectAxioms name)) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {name}: {ax}"

end FlocqPayloadTests
