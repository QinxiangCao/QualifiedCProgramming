import SetsClass.SetsDomain
import Lean.Elab.Term

/-! Product operations used by the SetsFastTac reduction whitelist. -/
namespace SetProd

class SETS_PROD (T1 : Type u) (T2 : Type v) (T : outParam (Type w)) where
  liftL : T1 → T
  liftR : T2 → T

@[match_pattern] abbrev Build_SETS_PROD (T1 : Type u) (T2 : Type v) (T : Type w)
    (liftL : T1 → T) (liftR : T2 → T) : SETS_PROD T1 T2 T :=
  ⟨liftL, liftR⟩

abbrev liftL {T1 : Type u} {T2 : Type v} {T : Type w} [p : SETS_PROD T1 T2 T] := p.liftL
abbrev liftR {T1 : Type u} {T2 : Type v} {T : Type w} [p : SETS_PROD T1 T2 T] := p.liftR

instance Prop_SETS_PROD (T : Type u) [Sets.SETS.{u,i,j} T] : SETS_PROD Prop T T where
  liftL P := Sets.prop_inj P
  liftR x := x

instance lift_SETS_PROD (A : Type u) (T1 : Type v) (T2 : Type w) (T : Type z)
    [p : SETS_PROD T1 T2 T] : SETS_PROD (A → T1) T2 (A → T) where
  liftL f a := p.liftL (f a)
  liftR y _ := p.liftR y

def prod {T1 : Type u} {T2 : Type v} {T : Type w}
    [Sets.SETS.{w,i,j} T] [SETS_PROD T1 T2 T] (x : T1) (y : T2) : T :=
  Sets.intersect (liftL (T2 := T2) x) (liftR (T1 := T1) y)

open Lean Meta Elab Term in
private def productOperand (stx : Term) : TermElabM Term := do
  let e ← elabTerm stx none
  let arg ← exprToSyntax e
  match ← whnf (← inferType e) with
  | .sort (.succ _) => `((Sets.full : $arg → Prop))
  | _ => pure arg

open Lean Elab Term in
elab "any_prod " x:term:max y:term:max : term <= expected => do
  let a ← productOperand x
  let b ← productOperand y
  elabTerm (← `(SetProd.prod $a $b)) expected

-- Opt in to the source product grammar alongside the existing sets notation.
scoped macro:76 x:term:76 " × " y:term:77 : term => `(any_prod ($x) ($y))

end SetProd
