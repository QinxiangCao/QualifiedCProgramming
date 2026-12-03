import Lean.Elab.Tactic
import Lean.Meta.Tactic.Delta

namespace AUXLib.ProjNotations

open Lean Elab Term Meta

-- A Rocq red step contracts computational redexes around one head definition.
-- Keep projections on named instances pending until that instance is unfolded.
-- Elaborating a Boolean `if` inserts an equality to true and a Decidable
-- instance. These are part of the eliminator, not definitions in the source.
private def boolGuard? (e : Expr) : Option Expr := do
  guard (e.isAppOfArity ``ite 5)
  let p := e.getArg! 1
  guard (p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Bool &&
    (p.getArg! 2).isConstOf ``Bool.true)
  return p.getArg! 1

private partial def redCompute (e : Expr) : MetaM Expr := do
  let e ← withConfig (fun cfg => { cfg with proj := .yes, zetaDelta := false }) <|
    withCanUnfoldPred (fun _ _ => pure false) (whnfCore e)
  if let some b := boolGuard? e then
    let b ← redCompute b
    if b.isConstOf ``Bool.true then return ← redCompute (e.getArg! 3)
    if b.isConstOf ``Bool.false then return ← redCompute (e.getArg! 4)
  return e

private partial def redOnce (e : Expr) : MetaM Expr := do
  let e ← redCompute e.consumeMData
  -- Nat numerals elaborate through OfNat in Lean; in Rocq they are constructors.
  if e.isAppOfArity ``OfNat.ofNat 3 && e.getAppArgs[0]!.isConstOf ``Nat then
    throwError "red_twice: numeral has no head definition"
  let head := e.getAppFn
  if let some b := boolGuard? e then
    let b' ← redOnce b
    let replaceGuard := fun (v : Expr) => v.replace fun t => if t == b then some b' else none
    let args := e.getAppArgs
    return ← redCompute (mkAppN head ((args.set! 1 (replaceGuard args[1]!)).set! 2 (replaceGuard args[2]!)))
  if let .proj structName i arg := head then
    let arg ← redOnce arg
    let proj := Expr.proj structName i arg
    let body ← projectCore? arg i
    return ← redCompute (mkAppN (body.getD proj) e.getAppArgs)
  if let .fvar v := head then
    if let some value := (← v.getDecl).value? (allowNondep := true) then
      return ← redCompute (mkAppN value e.getAppArgs)
  if let some name := head.constName? then
    if let some matcher ← getMatcherInfo? name then
      let args := e.getAppArgs
      let start := matcher.numParams + 1
      for i in [start:min args.size (start + matcher.numDiscrs)] do
        if let some discr ← observing? (redOnce args[i]!) then
          return ← redCompute (mkAppN head (args.set! i discr))
      throwError "red_twice: match has no reducible discriminant"
    if let .defnInfo _ ← getConstInfo name then
      if let some out ← delta? e then return ← redCompute out
  throwError "red_twice: no head definition to reduce in {e}"

local elab "red_twice% " t:term : term <= ty => do
  let e ← elabTermEnsuringType t ty
  redOnce (← redOnce (← instantiateMVars e))

scoped macro "red_twice " t:term : tactic => `(tactic| exact red_twice% $t)

class HasNrm (A : Type u) {B : outParam (Type v)} where
  get_nrm : A → B
export HasNrm (get_nrm)
instance {A : Type u} {B : Type v} : CoeHead (A → B) (@HasNrm A B) := ⟨HasNrm.mk⟩
instance {A : Type u} {B : Type v} : CoeFun (@HasNrm A B) (fun _ => A → B) := ⟨@HasNrm.get_nrm _ _⟩
scoped macro:100 x:term:100 ".(nrm)" : term => `(red_twice% (get_nrm $x))

class HasErr (A : Type u) {B : outParam (Type v)} where
  get_err : A → B
export HasErr (get_err)
instance {A : Type u} {B : Type v} : CoeHead (A → B) (@HasErr A B) := ⟨HasErr.mk⟩
instance {A : Type u} {B : Type v} : CoeFun (@HasErr A B) (fun _ => A → B) := ⟨@HasErr.get_err _ _⟩
scoped macro:100 x:term:100 ".(err)" : term => `(red_twice% (get_err $x))

class HasRet (A : Type u) {B : outParam (Type v)} where
  get_ret : A → B
export HasRet (get_ret)
instance {A : Type u} {B : Type v} : CoeHead (A → B) (@HasRet A B) := ⟨HasRet.mk⟩
instance {A : Type u} {B : Type v} : CoeFun (@HasRet A B) (fun _ => A → B) := ⟨@HasRet.get_ret _ _⟩
scoped macro:100 x:term:100 ".(ret)" : term => `(red_twice% (get_ret $x))

class HasBrk (A : Type u) {B : outParam (Type v)} where
  get_brk : A → B
export HasBrk (get_brk)
instance {A : Type u} {B : Type v} : CoeHead (A → B) (@HasBrk A B) := ⟨HasBrk.mk⟩
instance {A : Type u} {B : Type v} : CoeFun (@HasBrk A B) (fun _ => A → B) := ⟨@HasBrk.get_brk _ _⟩
scoped macro:100 x:term:100 ".(brk)" : term => `(red_twice% (get_brk $x))

class HasCnt (A : Type u) {B : outParam (Type v)} where
  get_cnt : A → B
export HasCnt (get_cnt)
instance {A : Type u} {B : Type v} : CoeHead (A → B) (@HasCnt A B) := ⟨HasCnt.mk⟩
instance {A : Type u} {B : Type v} : CoeFun (@HasCnt A B) (fun _ => A → B) := ⟨@HasCnt.get_cnt _ _⟩
scoped macro:100 x:term:100 ".(cnt)" : term => `(red_twice% (get_cnt $x))

namespace Example.StateA
structure StateA where
  Build_StateA ::
  nrm : Nat
  err : Nat
export StateA (Build_StateA nrm err)
instance StateA_nrm : @HasNrm StateA Nat := ⟨nrm⟩
instance StateA_err : @HasErr StateA Nat := ⟨err⟩
end Example.StateA

namespace Example.StateB
structure StateB where
  Build_StateB ::
  nrm : Nat
  err : Bool
export StateB (Build_StateB nrm err)
instance StateB_nrm : @HasNrm StateB Nat := ⟨nrm⟩
instance StateB_err : @HasErr StateB Bool := ⟨err⟩
end Example.StateB

open scoped AUXLib.ProjNotations

@[scoped app_unexpander Example.StateA.StateA.nrm, scoped app_unexpander Example.StateB.StateB.nrm]
private def printNrm : Lean.PrettyPrinter.Unexpander
  | `($_ $x) => `($x.(nrm))
  | _ => throw ()

@[scoped app_unexpander Example.StateA.StateA.err, scoped app_unexpander Example.StateB.StateB.err]
private def printErr : Lean.PrettyPrinter.Unexpander
  | `($_ $x) => `($x.(err))
  | _ => throw ()

namespace Example
-- Abstract example values declared by ProjNotations.v.
axiom a : StateA.StateA
axiom b : StateB.StateB
end Example
end AUXLib.ProjNotations
