import Flocq.IEEE754.Binary
import Flocq.IEEE754.Bits

open Coq.Numbers.BinNums Coq.Floats.SpecFloat
namespace FlocqIntegerOracle

def encode : spec_float → List Int
  | S754_zero s => [0, if s then 1 else 0, 0, 0]
  | S754_infinity s => [1, if s then 1 else 0, 0, 0]
  | S754_nan => [2, 0, 0, 0]
  | S754_finite s m e => [3, if s then 1 else 0, m.toInt, e]

def formats : List (Int × Int) := [(3,4), (24,128), (53,1024), (113,16384)]
def mantissas : List Int := [-9,-3,-2,-1,0,1,2,3,9]
def exponents : List Int :=
  [-16495,-1075,-1074,-150,-149,-24,-4,-1,0,1,4,104,971,16271,16384]
def locations := [loc_Exact, loc_Inexact .lt, loc_Inexact .eq, loc_Inexact .gt]
open Flocq.IEEE754.BinarySingleNaN in
def modes := [mode_NE, mode_ZR, mode_DN, mode_UP, mode_NA]
def samples := [S754_zero false, S754_zero true, S754_infinity false,
  S754_infinity true, S754_nan] ++
  ([-3,-1,1,3] : List Int).flatMap (fun m =>
    ([-5,0,3] : List Int).map (fun e => binary_normalize 3 4 m e false))

def normalizations := formats.flatMap fun pe => mantissas.flatMap fun m =>
  exponents.flatMap fun e => encode (binary_normalize pe.1 pe.2 m e true)
def operations := samples.flatMap fun x => samples.flatMap fun y =>
  encode (SFadd 3 4 x y) ++ encode (SFsub 3 4 x y) ++
  encode (SFmul 3 4 x y) ++ encode (SFdiv 3 4 x y)
def adjacent := samples.flatMap fun x => encode (SFsqrt 3 4 x) ++
  encode (SFsucc 3 4 x) ++ encode (SFpred 3 4 x) ++
  encode (SFfrexp 3 4 x).1 ++ [(SFfrexp 3 4 x).2]
def shifts := mantissas.flatMap fun m => [false,true].flatMap fun r =>
  [false,true].flatMap fun s => ([-2,0,1,2,3] : List Int).flatMap fun n =>
    let (v,e) := shr (Build_shr_record m r s) (-3) n
    [v.shr_m, if v.shr_r then 1 else 0, if v.shr_s then 1 else 0, e]
def rounded := modes.flatMap fun md => [false,true].flatMap fun s =>
  ([-3,-1,0,1,2,3,7,8,15,16,17] : List Int).flatMap fun m =>
    ([-8,-4,0,3,5] : List Int).flatMap fun e => locations.flatMap fun l =>
      encode (Flocq.IEEE754.BinarySingleNaN.binary_round_aux 3 4 md s m e l)
def aligned := modes.flatMap fun md => [false,true].flatMap fun s =>
  ([1,3,17] : List positive).flatMap fun p =>
    ([-8,-4,0,3,5] : List Int).flatMap fun e =>
      encode (Flocq.IEEE754.BinarySingleNaN.binary_round 3 4 md s p e)

def provedNormalizations := formats.flatMap fun pe =>
  if hp : 0 < pe.1 then
    if he : pe.1 < pe.2 then
      modes.flatMap fun md => mantissas.flatMap fun m => exponents.flatMap fun e =>
        [false, true].flatMap fun s => encode (Flocq.IEEE754.BinarySingleNaN.B2SF
          (Flocq.IEEE754.BinarySingleNaN.binary_normalize pe.1 pe.2 ⟨hp⟩ ⟨he⟩ md m e s))
    else []
  else []

-- Precision one has no legal payload NaN, but is legal for BinarySingleNaN.
def smallFormats : List (Int × Int) := [(1,2), (1,3), (2,3), (2,4)]
def smallMantissas : List Int :=
  [-17,-16,-15,-9,-8,-7,-5,-4,-3,-2,-1,0,1,2,3,4,5,7,8,9,15,16,17]
def smallExponents : List Int := [-8,-6,-4,-3,-2,-1,0,1,2,3,4,5]
def smallPrecisionNormalizations := smallFormats.flatMap fun pe =>
  if hp : 0 < pe.1 then
    if he : pe.1 < pe.2 then
      modes.flatMap fun md => smallMantissas.flatMap fun m => smallExponents.flatMap fun e =>
        [false, true].flatMap fun s => encode (Flocq.IEEE754.BinarySingleNaN.B2SF
          (Flocq.IEEE754.BinarySingleNaN.binary_normalize pe.1 pe.2 ⟨hp⟩ ⟨he⟩ md m e s))
    else []
  else []

def classify_code (f : spec_float) : Int :=
  match SFclassify 3 f with
  | .PNormal => 0 | .NNormal => 1 | .PSubn => 2 | .NSubn => 3 | .PZero => 4
  | .NZero => 5 | .PInf => 6 | .NInf => 7 | .NaN => 8

def observations := samples.flatMap fun x =>
  encode (SFopp x) ++ encode (SFabs x) ++ [classify_code x, (SFnormfr_mantissa 3 x : Int)] ++
  samples.flatMap (fun y => ([
    match SFcompare x y with | none => 3 | some .lt => 0 | some .eq => 1 | some .gt => 2,
    if SFeqb x y then 1 else 0, if SFltb x y then 1 else 0, if SFleb x y then 1 else 0] : List Int))

open Flocq.IEEE754 in
def encodeFull : Binary.full_float → List Int
  | .F754_zero s => [0, if s then 1 else 0, 0, 0]
  | .F754_infinity s => [1, if s then 1 else 0, 0, 0]
  | .F754_nan s p => [2, if s then 1 else 0, p.toInt, 0]
  | .F754_finite s m e => [3, if s then 1 else 0, m.toInt, e]

open Flocq.IEEE754 in
def payloadSamples : List (Binary.binary_float 3 4) :=
  [.B754_zero false, .B754_zero true, .B754_infinity false, .B754_infinity true,
    .B754_nan false 1 (by decide), .B754_nan true 3 (by decide)] ++
  ([-3,-1,1,3] : List Int).flatMap fun m => ([-5,0,3] : List Int).map fun e =>
    Binary.binary_normalize 3 4 ⟨by decide⟩ ⟨by decide⟩ .mode_NE m e false

open Flocq.IEEE754 in
def payloadNaN (_ _ : Binary.binary_float 3 4) :
    {x : Binary.binary_float 3 4 // Binary.is_nan 3 4 x = true} :=
  ⟨.B754_nan true 3 (by decide), rfl⟩

open Flocq.IEEE754 in
def payloadOperations := modes.flatMap fun md => payloadSamples.flatMap fun x =>
  payloadSamples.flatMap fun y =>
    [Binary.Bplus 3 4 ⟨by decide⟩ ⟨by decide⟩ payloadNaN md x y,
     Binary.Bminus 3 4 ⟨by decide⟩ ⟨by decide⟩ payloadNaN md x y,
     Binary.Bmult 3 4 ⟨by decide⟩ ⟨by decide⟩ payloadNaN md x y,
     Binary.Bdiv 3 4 ⟨by decide⟩ ⟨by decide⟩ payloadNaN md x y].flatMap fun z =>
       encodeFull (Binary.B2FF 3 4 z)

open Flocq.IEEE754 in
def payloadBridges := payloadSamples.flatMap fun x =>
  encodeFull (Binary.B2FF 3 4 x) ++
  encode (BinarySingleNaN.B2SF (Binary.B2BSN 3 4 x)) ++
  encodeFull (Binary.B2FF 3 4 (Binary.BSN2B 3 4 (payloadNaN x x) (Binary.B2BSN 3 4 x))) ++
  encodeFull (Binary.B2FF 3 4 (Binary.Bopp 3 4 (fun y => payloadNaN y y) x))

-- Exhaust all six-bit encodings, plus one complete period below/above range.
open Flocq.IEEE754 in
def smallCodec := (List.range 192).flatMap fun n =>
  let z : Int := (n : Int) - 64
  let x := Bits.binary_float_of_bits 2 3 (by decide) (by decide) (by decide) z
  encodeFull (Binary.B2FF 3 4 x) ++ [Bits.bits_of_binary_float 2 3 x]

def codecInputs32 : List Int :=
  [-1, 0, 1, 0x007fffff, 0x00800000, 0x3f800000, 0x7f7fffff, 0x7f800000,
   0x7f800001, 0x7fc12345, 0x80000000, 0x80000001, 0xff800000, 0xffffffff,
   2 ^ 32, 2 ^ 33 - 1]
def codecInputs64 : List Int :=
  [-1, 0, 1, 0x000fffffffffffff, 0x0010000000000000, 0x3ff0000000000000,
   0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff0000000000001, 0x7ff8123456789abc,
   0x8000000000000000, 0x8000000000000001, 0xfff0000000000000, 0xffffffffffffffff,
   2 ^ 64, 2 ^ 65 - 1]
def codecInputs128 : List Int :=
  [-1, 0, 1, 2 ^ 112 - 1, 2 ^ 112, 16383 * 2 ^ 112,
   2 ^ 127 - 2 ^ 112 - 1, 2 ^ 127 - 2 ^ 112,
   2 ^ 127 - 2 ^ 112 + 1, 2 ^ 127 - 2 ^ 111 + 42,
   2 ^ 127, 2 ^ 127 + 1, 2 ^ 128 - 2 ^ 112, 2 ^ 128 - 1,
   2 ^ 128, 2 ^ 129 - 1]

open Flocq.IEEE754 in
def standardCodecs :=
  codecInputs32.flatMap (fun z =>
    let x := Bits.b32_of_bits z
    encodeFull (Binary.B2FF 24 128 x) ++ [Bits.bits_of_b32 x]) ++
  codecInputs64.flatMap (fun z =>
    let x := Bits.b64_of_bits z
    encodeFull (Binary.B2FF 53 1024 x) ++ [Bits.bits_of_b64 x]) ++
  codecInputs128.flatMap (fun z =>
    let x := Bits.binary_float_of_bits 112 15 (by decide) (by decide) (by decide) z
    encodeFull (Binary.B2FF 113 16384 x) ++ [Bits.bits_of_binary_float 112 15 x])

end FlocqIntegerOracle

open FlocqIntegerOracle in
def main : IO Unit := do
  IO.println (normalizations ++ operations ++ adjacent ++ shifts ++ rounded ++ aligned ++ observations ++
    provedNormalizations ++ smallPrecisionNormalizations ++ payloadOperations ++ payloadBridges ++
    smallCodec ++ standardCodecs)
