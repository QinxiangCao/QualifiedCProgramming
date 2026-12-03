import Coq.Numbers.BinNums
import Coq.Floats.FloatClass
import Batteries.Data.Nat.Basic

/-!
Coq 8.20.1 `Floats/SpecFloat.v`. Computation uses integers only.
`comparison` is represented by `Ordering`; signed division uses `Int.fdiv`.
-/
namespace Coq.Floats.SpecFloat

open Coq.Numbers.BinNums Coq.Floats.FloatClass

inductive spec_float : Type where
  | S754_zero (s : Bool)
  | S754_infinity (s : Bool)
  | S754_nan
  | S754_finite (s : Bool) (m : positive) (e : Int)
  deriving DecidableEq, Repr

export spec_float (S754_zero S754_infinity S754_nan S754_finite)

def emin (prec emax : Int) : Int := 3 - emax - prec
def fexp (prec emax e : Int) : Int := max (e - prec) (emin prec emax)

def digits2_pos : positive → positive
  | .xH => .xH
  | .xO p | .xI p => (digits2_pos p).succ

def Zdigits2 (n : Int) : Int :=
  if n = 0 then n else (digits2_pos (positive.ofNat n.natAbs)).toInt

def canonical_mantissa (prec emax : Int) (m : positive) (e : Int) : Bool :=
  decide (fexp prec emax ((digits2_pos m).toInt + e) = e)

def bounded (prec emax : Int) (m : positive) (e : Int) : Bool :=
  canonical_mantissa prec emax m e && decide (e ≤ emax - prec)

def valid_binary (prec emax : Int) : spec_float → Bool
  | S754_finite _ m e => bounded prec emax m e
  | _ => true

def iter_pos {α : Sort u} (f : α → α) : positive → α → α
  | .xI n, x => iter_pos f n (iter_pos f n (f x))
  | .xO n, x => iter_pos f n (iter_pos f n x)
  | .xH, x => f x

inductive location : Type where
  | loc_Exact
  | loc_Inexact (c : Ordering)
  deriving DecidableEq, Repr

export location (loc_Exact loc_Inexact)

structure shr_record where
  Build_shr_record ::
  shr_m : Int
  shr_r : Bool
  shr_s : Bool
  deriving DecidableEq, Repr

export shr_record (Build_shr_record shr_m shr_r shr_s)

def shr_1 (mrs : shr_record) : shr_record :=
  ⟨mrs.shr_m.tdiv 2, decide (mrs.shr_m.natAbs % 2 = 1), mrs.shr_r || mrs.shr_s⟩

def loc_of_shr_record : shr_record → location
  | ⟨_, false, false⟩ => loc_Exact
  | ⟨_, false, true⟩ => loc_Inexact .lt
  | ⟨_, true, false⟩ => loc_Inexact .eq
  | ⟨_, true, true⟩ => loc_Inexact .gt

def shr_record_of_loc (m : Int) : location → shr_record
  | loc_Exact => ⟨m, false, false⟩
  | loc_Inexact .lt => ⟨m, false, true⟩
  | loc_Inexact .eq => ⟨m, true, false⟩
  | loc_Inexact .gt => ⟨m, true, true⟩

def shr (mrs : shr_record) (e n : Int) : shr_record × Int :=
  if 0 < n then (iter_pos shr_1 (positive.ofInt n) mrs, e + n) else (mrs, e)

def shr_fexp (prec emax m e : Int) (l : location) : shr_record × Int :=
  shr (shr_record_of_loc m l) e (fexp prec emax (Zdigits2 m + e) - e)

def round_nearest_even (mx : Int) : location → Int
  | loc_Exact | loc_Inexact .lt => mx
  | loc_Inexact .eq => if mx % 2 = 0 then mx else mx + 1
  | loc_Inexact .gt => mx + 1

def binary_round_aux (prec emax : Int) (sx : Bool) (mx ex : Int)
    (lx : location) : spec_float :=
  let (mrs', e') := shr_fexp prec emax mx ex lx
  let (mrs'', e'') := shr_fexp prec emax
    (round_nearest_even mrs'.shr_m (loc_of_shr_record mrs')) e' loc_Exact
  if mrs''.shr_m = 0 then S754_zero sx
  else if 0 < mrs''.shr_m then
    if e'' ≤ emax - prec then S754_finite sx (positive.ofInt mrs''.shr_m) e''
    else S754_infinity sx
  else S754_nan

def shl_align (mx : positive) (ex ex' : Int) : positive × Int :=
  if ex' < ex then (mx.shiftLeft (ex - ex').toNat, ex') else (mx, ex)

def binary_round (prec emax : Int) (sx : Bool) (mx : positive) (ex : Int) : spec_float :=
  let (mz, ez) := shl_align mx ex (fexp prec emax ((digits2_pos mx).toInt + ex))
  binary_round_aux prec emax sx mz.toInt ez loc_Exact

def binary_normalize (prec emax m e : Int) (szero : Bool) : spec_float :=
  if m = 0 then S754_zero szero
  else binary_round prec emax (decide (m < 0)) (positive.ofNat m.natAbs) e

def SFopp : spec_float → spec_float
  | S754_nan => S754_nan
  | S754_infinity sx => S754_infinity (!sx)
  | S754_finite sx mx ex => S754_finite (!sx) mx ex
  | S754_zero sx => S754_zero (!sx)

def SFabs : spec_float → spec_float
  | S754_nan => S754_nan
  | S754_infinity _ => S754_infinity false
  | S754_finite _ mx ex => S754_finite false mx ex
  | S754_zero _ => S754_zero false

def SFcompare : spec_float → spec_float → Option Ordering
  | S754_nan, _ | _, S754_nan => none
  | S754_infinity s1, S754_infinity s2 =>
      some (if s1 == s2 then .eq else if s1 then .lt else .gt)
  | S754_infinity s, _ => some (if s then .lt else .gt)
  | _, S754_infinity s => some (if s then .gt else .lt)
  | S754_finite s _ _, S754_zero _ => some (if s then .lt else .gt)
  | S754_zero _, S754_finite s _ _ => some (if s then .gt else .lt)
  | S754_zero _, S754_zero _ => some .eq
  | S754_finite s1 m1 e1, S754_finite s2 m2 e2 => some (
      if s1 != s2 then if s1 then .lt else .gt
      else
        let c := match compare e1 e2 with
          | .eq => compare m1.toNat m2.toNat
          | c => c
        if s1 then c.swap else c)

def SFeqb (f1 f2 : spec_float) : Bool := SFcompare f1 f2 == some .eq
def SFltb (f1 f2 : spec_float) : Bool := SFcompare f1 f2 == some .lt
def SFleb (f1 f2 : spec_float) : Bool :=
  match SFcompare f1 f2 with
  | some .lt | some .eq => true
  | _ => false

def SFclassify (prec : Int) : spec_float → float_class
  | S754_nan => NaN
  | S754_infinity false => PInf
  | S754_infinity true => NInf
  | S754_zero false => PZero
  | S754_zero true => NZero
  | S754_finite false m _ => if digits2_pos m = positive.ofInt prec then PNormal else PSubn
  | S754_finite true m _ => if digits2_pos m = positive.ofInt prec then NNormal else NSubn

def SFmul (prec emax : Int) : spec_float → spec_float → spec_float
  | S754_nan, _ | _, S754_nan => S754_nan
  | S754_infinity sx, S754_infinity sy
  | S754_infinity sx, S754_finite sy _ _
  | S754_finite sx _ _, S754_infinity sy => S754_infinity (xor sx sy)
  | S754_infinity _, S754_zero _ | S754_zero _, S754_infinity _ => S754_nan
  | S754_finite sx _ _, S754_zero sy
  | S754_zero sx, S754_finite sy _ _
  | S754_zero sx, S754_zero sy => S754_zero (xor sx sy)
  | S754_finite sx mx ex, S754_finite sy my ey =>
      binary_round_aux prec emax (xor sx sy) (mx.mul my).toInt (ex + ey) loc_Exact

def cond_Zopp (b : Bool) (m : Int) : Int := if b then -m else m

def SFadd (prec emax : Int) : spec_float → spec_float → spec_float
  | S754_nan, _ | _, S754_nan => S754_nan
  | x@(.S754_infinity sx), S754_infinity sy => if sx == sy then x else S754_nan
  | x@(.S754_infinity _), _ => x
  | _, y@(.S754_infinity _) => y
  | x@(.S754_zero sx), S754_zero sy => if sx == sy then x else S754_zero false
  | S754_zero _, y => y
  | x, S754_zero _ => x
  | S754_finite sx mx ex, S754_finite sy my ey =>
      let ez := min ex ey
      binary_normalize prec emax
        (cond_Zopp sx (shl_align mx ex ez).1.toInt +
          cond_Zopp sy (shl_align my ey ez).1.toInt) ez false

def SFsub (prec emax : Int) : spec_float → spec_float → spec_float
  | S754_nan, _ | _, S754_nan => S754_nan
  | x@(.S754_infinity sx), S754_infinity sy => if sx == !sy then x else S754_nan
  | x@(.S754_infinity _), _ => x
  | _, S754_infinity sy => S754_infinity (!sy)
  | x@(.S754_zero sx), S754_zero sy => if sx == !sy then x else S754_zero false
  | S754_zero _, S754_finite sy my ey => S754_finite (!sy) my ey
  | x, S754_zero _ => x
  | S754_finite sx mx ex, S754_finite sy my ey =>
      let ez := min ex ey
      binary_normalize prec emax
        (cond_Zopp sx (shl_align mx ex ez).1.toInt -
          cond_Zopp sy (shl_align my ey ez).1.toInt) ez false

def new_location_even (nb_steps k : Int) : location :=
  if k = 0 then loc_Exact else loc_Inexact (compare (2 * k) nb_steps)

def new_location_odd (nb_steps k : Int) : location :=
  if k = 0 then loc_Exact else loc_Inexact (
    match compare (2 * k + 1) nb_steps with
    | .lt | .eq => .lt
    | .gt => .gt)

def new_location (nb_steps : Int) : Int → location :=
  if nb_steps % 2 = 0 then new_location_even nb_steps else new_location_odd nb_steps

def SFdiv_core_binary (prec emax m1 e1 m2 e2 : Int) : (Int × Int) × location :=
  let d1 := Zdigits2 m1
  let d2 := Zdigits2 m2
  let e' := min (fexp prec emax (d1 + e1 - (d2 + e2))) (e1 - e2)
  let s := e1 - e2 - e'
  let m' := if 0 < s then m1 * 2 ^ s.toNat else if s = 0 then m1 else 0
  ((m'.fdiv m2, e'), new_location m2 (m'.fmod m2))

def SFdiv (prec emax : Int) : spec_float → spec_float → spec_float
  | S754_nan, _ | _, S754_nan => S754_nan
  | S754_infinity _, S754_infinity _ => S754_nan
  | S754_infinity sx, S754_finite sy _ _
  | S754_infinity sx, S754_zero sy
  | S754_finite sx _ _, S754_zero sy => S754_infinity (xor sx sy)
  | S754_finite sx _ _, S754_infinity sy
  | S754_zero sx, S754_infinity sy
  | S754_zero sx, S754_finite sy _ _ => S754_zero (xor sx sy)
  | S754_zero _, S754_zero _ => S754_nan
  | S754_finite sx mx ex, S754_finite sy my ey =>
      let ((mz, ez), lz) := SFdiv_core_binary prec emax mx.toInt ex my.toInt ey
      binary_round_aux prec emax (xor sx sy) mz ez lz

def SFsqrt_core_binary (prec emax m e : Int) : (Int × Int) × location :=
  let d := Zdigits2 m
  let e' := min (fexp prec emax ((d + e + 1).fdiv 2)) (e.fdiv 2)
  let s := e - 2 * e'
  let m' := if 0 < s then m * 2 ^ s.toNat else if s = 0 then m else 0
  let q : Int := Nat.sqrt m'.toNat
  let r := if m' < 0 then 0 else m' - q * q
  let l := if r = 0 then loc_Exact else loc_Inexact (if r ≤ q then .lt else .gt)
  ((q, e'), l)

def SFsqrt (prec emax : Int) : spec_float → spec_float
  | S754_nan => S754_nan
  | x@(.S754_infinity false) => x
  | S754_infinity true | S754_finite true _ _ => S754_nan
  | x@(.S754_zero _) => x
  | S754_finite false mx ex =>
      let ((mz, ez), lz) := SFsqrt_core_binary prec emax mx.toInt ex
      binary_round_aux prec emax false mz ez lz

def SFnormfr_mantissa (prec : Int) : spec_float → Nat
  | S754_finite _ mx ex => if ex = -prec then mx.toNat else 0
  | _ => 0

def SFldexp (prec emax : Int) (f : spec_float) (e : Int) : spec_float :=
  match f with
  | S754_finite sx mx ex => binary_round prec emax sx mx (ex + e)
  | _ => f

def SFfrexp (prec emax : Int) (f : spec_float) : spec_float × Int :=
  match f with
  | S754_finite sx mx ex =>
      if (positive.ofInt prec).toNat ≤ (digits2_pos mx).toNat then
        (S754_finite sx mx (-prec), ex + prec)
      else
        let d := prec - (digits2_pos mx).toInt
        (S754_finite sx (mx.shiftLeft (positive.ofInt d).toNat) (-prec), ex + prec - d)
  | _ => (f, -2 * emax - prec)

def SFone (prec emax : Int) : spec_float := binary_round prec emax false 1 0
def SFulp (prec emax : Int) (x : spec_float) : spec_float :=
  SFldexp prec emax (SFone prec emax) (fexp prec emax (SFfrexp prec emax x).2)

def SFpred_pos (prec emax : Int) (x : spec_float) : spec_float :=
  match x with
  | S754_finite _ mx _ =>
      let d := if positive.xO mx = positive.shiftLeft 1 (positive.ofInt prec).toNat then
          SFldexp prec emax (SFone prec emax) (fexp prec emax ((SFfrexp prec emax x).2 - 1))
        else SFulp prec emax x
      SFsub prec emax x d
  | _ => x

def SFmax_float (prec emax : Int) : spec_float :=
  S754_finite false ((positive.shiftLeft 1 (positive.ofInt prec).toNat).sub 1) (emax - prec)

def SFsucc (prec emax : Int) (x : spec_float) : spec_float :=
  match x with
  | S754_zero _ => SFldexp prec emax (SFone prec emax) (emin prec emax)
  | S754_infinity false => x
  | S754_infinity true => SFopp (SFmax_float prec emax)
  | S754_nan => x
  | S754_finite false _ _ => SFadd prec emax x (SFulp prec emax x)
  | S754_finite true _ _ => SFopp (SFpred_pos prec emax (SFopp x))

def SFpred (prec emax : Int) (f : spec_float) : spec_float :=
  SFopp (SFsucc prec emax (SFopp f))

end Coq.Floats.SpecFloat
