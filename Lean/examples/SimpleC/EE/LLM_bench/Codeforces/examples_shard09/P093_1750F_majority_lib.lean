import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
namespace CF09P093
open AUXLib SumLib
noncomputable section

def SpreadStep (a b:List Int) : Prop :=
  ∃i j:Int,(0≤i ∧ i<j) ∧ j<Zlength a ∧ Znth i a 0=1 ∧ Znth j a 0=1 ∧
    2*(sublist i (j+1) a).foldr (·+·) 0≥j-i+1 ∧ Zlength b=Zlength a ∧
    ∀q,0≤q ∧ q<Zlength a → Znth q b 0=if i≤q ∧ q≤j then 1 else Znth q a 0
def Rated (s:List Int) : Prop :=
  ∃st:List (List Int),st≠[] ∧ Znth 0 st []=s ∧ Forall (fun x => x=1) (Znth (Zlength st-1) st []) ∧
    ∀i,0≤i ∧ i<Zlength st-1 → SpreadStep (Znth i st []) (Znth (i+1) st [])
def AllBinary (n:Int) (ss:List (List Int)) : Prop :=
  ss.Nodup ∧ ∀s,s∈ss ↔ Zlength s=n ∧ Forall (fun x => x=0 ∨ x=1) s
def Pre (_n _m:Int) : Prop := True
def Spec (n m out:Int) : Prop :=
  ∃ss,AllBinary n ss ∧ out=(SumLib.sum (fun i:Int => (0≤i ∧ i<Zlength ss) ∧ Rated (Znth i ss []))
    (_finite := finite_Z_range' 0 (Zlength ss) (fun i => Rated (Znth i ss []))) (fun _ => 1))%m

def Pow2Mod (k m:Int) : Int := (if k<0 then 0 else (2:Int)^k.toNat)%m
def SomeList (l:List Int) : List (Option Int) := l.map some
def SomeListUndefTail (l:List Int) : List (Option Int) := SomeList l++[none]
def Zeros (k:Int) : List Int := List.replicate k.toNat 0
def Wfun (lQ:List Int) (d j m:Int) : Int :=
  let w0:=1%m
  let Lmax:=d-(d+j+2)/2
  let w1:=if 1≤Lmax then (w0+Pow2Mod Lmax m-1%m+m)%m else w0
  let D:=d-j-1
  if 0≤D then (w1+Znth D lQ 0)%m else w1
def BrowEntry (lA lQ:List Int) (i j m:Int) : Int := Znth j lA 0*Wfun lQ (i-j) j m%m
def BlockedNat (lA lQ:List Int) (i m:Int) : Nat → Int
  | 0 => 0
  | k+1 => (BlockedNat lA lQ i m k+BrowEntry lA lQ i (k+1:Int) m)%m
def Blocked (lA lQ:List Int) (i m c:Int) : Int := BlockedNat lA lQ i m c.toNat
def ARowVal (lA lQ:List Int) (i m:Int) : Int := ((Pow2Mod (i-1) m-Blocked lA lQ i m (i-1))%m+m)%m
def RowC (lA lQ:List Int) (i m q:Int) : Int :=
  if q=0 then 0 else if q<i then BrowEntry lA lQ i q m else ARowVal lA lQ i m
def RunNat (lA lQ:List Int) (i m:Int) : Nat → Int
  | 0 => 0
  | k+1 => (RunNat lA lQ i m k+RowC lA lQ i m (k:Int))%m
def RunUpto (lA lQ:List Int) (i m c:Int) : Int := RunNat lA lQ i m c.toNat
def PEntry (lA lQ:List Int) (i m q:Int) : Int := RunUpto lA lQ i m (q+1)
def QAfterNat (lQ lA:List Int) (i m n:Int) : Nat → List Int
  | 0 => lQ
  | k+1 =>
    let next:=QAfterNat lQ lA i m n k
    let t:=(k:Int)
    if i+t≤2*n then replace_Znth (i+t) ((Znth (i+t) next 0+PEntry lA lQ i m t)%m) next else next
def DPNat (m n:Int) : Nat → List Int×List Int
  | 0 => (Zeros (n+2),Zeros (2*n+4))
  | k+1 =>
    let st:=DPNat m n k
    let i:=(k+1:Int)
    (replace_Znth i (ARowVal st.1 st.2 i m) st.1,QAfterNat st.2 st.1 i m n i.toNat)
def DPA (m n i:Int) : List Int := (DPNat m n i.toNat).1
def DPQ (m n i:Int) : List Int := (DPNat m n i.toNat).2
def RowBrow (m n i j:Int) : Int := BrowEntry (DPA m n (i-1)) (DPQ m n (i-1)) i j m
def RowBlocked (m n i c:Int) : Int := Blocked (DPA m n (i-1)) (DPQ m n (i-1)) i m c
def RowP (m n i q:Int) : Int := PEntry (DPA m n (i-1)) (DPQ m n (i-1)) i m q
def RowRun (m n i c:Int) : Int := RunUpto (DPA m n (i-1)) (DPQ m n (i-1)) i m c
def QPartial (m n i t:Int) : List Int := QAfterNat (DPQ m n (i-1)) (DPA m n (i-1)) i m n t.toNat
end
end CF09P093
