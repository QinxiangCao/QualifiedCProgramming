import SimpleC.SL.PredModule.DllPred
import Lean.PrivateName
import Lean.Util.CollectAxioms

open Unifysl.LogicGenerator.demo932
open SimpleC.SL.PredModule.GenericDllPredSig
open Lean Elab Command

namespace GenericDllPredTests

-- All types explicitly begin with only the separation-logic context and an
-- arbitrary data type. No Arch, Endian, CEnv, scalar store or field-name argument.
def signature_dlistrep :
    (R : Facade.Context.{0, 0}) → {A : Type} →
    (store_data : Int → A → R.expr) →
    (store_next store_prev : Int → Int → R.expr) →
    Int → Int → List A → R.expr := @generic_dlistrep

def signature_dllseg :
    (R : Facade.Context.{0, 0}) → {A : Type} →
    (store_data : Int → A → R.expr) →
    (store_next store_prev : Int → Int → R.expr) →
    Int → Int → Int → Int → List A → R.expr := @generic_dllseg

def signature_store_queue :
    (R : Facade.Context.{0, 0}) → {A : Type} →
    (store_data : Int → A → R.expr) →
    (store_next store_prev : Int → Int → R.expr) →
    (Int → Int → R.expr) → (Int → Int → R.expr) → Int → List A → R.expr :=
  @generic_store_queue

theorem signature_generic_dllseg_len1 :
    (R : Facade.Context.{0, 0}) → {A : Type} →
    (store_data : Int → A → R.expr) →
    (store_next store_prev : Int → Int → R.expr) →
    ∀ (x px nx : Int) (a : A) (hx : x ≠ 0),
    R.derivable1
      (R.sepcon (R.sepcon (store_data x a) (store_next x nx)) (store_prev x px))
      (generic_dllseg R store_data store_next store_prev x nx px x [a]) :=
  @generic_dllseg_len1

theorem signature_generic_dllseg_dllseg :
    (R : Facade.Context.{0, 0}) → {A : Type} →
    (store_data : Int → A → R.expr) →
    (store_next store_prev : Int → Int → R.expr) →
    ∀ (x y z px py pz : Int) (l1 l2 : List A),
    R.derivable1
      (R.sepcon (generic_dllseg R store_data store_next store_prev x y px py l1)
        (generic_dllseg R store_data store_next store_prev y z py pz l2))
      (generic_dllseg R store_data store_next store_prev x z px pz (l1 ++ l2)) :=
  @generic_dllseg_dllseg

theorem signature_generic_dllseg_head_zero :
    (R : Facade.Context.{0, 0}) → {A : Type} →
    (store_data : Int → A → R.expr) →
    (store_next store_prev : Int → Int → R.expr) →
    ∀ (x y px py : Int) (l : List A) (hx : x = 0),
    R.derivable1 (generic_dllseg R store_data store_next store_prev x y px py l)
      (R.andp (R.coq_prop (y = 0)) (R.andp (R.coq_prop (px = py))
        (R.andp (R.coq_prop (l = [])) R.emp))) :=
  @generic_dllseg_head_zero

theorem signature_generic_dllseg_head_neq :
    (R : Facade.Context.{0, 0}) → {A : Type} →
    (store_data : Int → A → R.expr) →
    (store_next store_prev : Int → Int → R.expr) →
    ∀ (x y px py : Int) (l : List A) (hxy : x ≠ y),
    R.derivable1 (generic_dllseg R store_data store_next store_prev x y px py l)
      (R.exp Int fun z => R.exp A fun a => R.exp (List A) fun rest =>
        R.andp (R.coq_prop (l = a :: rest))
          (R.sepcon (R.sepcon (R.sepcon (store_data x a) (store_next x z))
            (store_prev x px))
            (generic_dllseg R store_data store_next store_prev z y x py rest))) :=
  @generic_dllseg_head_neq

theorem signature_generic_dllseg_head_neq_destruct_tail_aux :
    (R : Facade.Context.{0, 0}) → {A : Type} →
    (store_data : Int → A → R.expr) →
    (store_next store_prev : Int → Int → R.expr) →
    ∀ (x y px py : Int) (l : List A),
    R.derivable1 (generic_dllseg R store_data store_next store_prev x y px py l)
      (R.orp
        (R.andp (R.coq_prop (x = y)) (R.andp (R.coq_prop (px = py))
          (R.andp (R.coq_prop (l = [])) R.emp)))
        (R.exp Int fun z => R.exp (List A) fun rest => R.exp A fun a =>
          R.andp (R.coq_prop (py ≠ 0)) (R.andp (R.coq_prop (l = rest ++ [a]))
            (R.sepcon (R.sepcon (R.sepcon
              (generic_dllseg R store_data store_next store_prev x py px z rest)
              (store_data py a)) (store_next py y)) (store_prev py z))))) :=
  @generic_dllseg_head_neq_destruct_tail_aux

theorem signature_generic_dllseg_head_neq_destruct_tail :
    (R : Facade.Context.{0, 0}) → {A : Type} →
    (store_data : Int → A → R.expr) →
    (store_next store_prev : Int → Int → R.expr) →
    ∀ (x y px py : Int) (l : List A)
    (hxy : x ≠ y),
    R.derivable1 (generic_dllseg R store_data store_next store_prev x y px py l)
      (R.exp Int fun z => R.exp (List A) fun rest => R.exp A fun a =>
        R.andp (R.coq_prop (py ≠ 0)) (R.andp (R.coq_prop (l = rest ++ [a]))
          (R.sepcon (R.sepcon (R.sepcon
            (generic_dllseg R store_data store_next store_prev x py px z rest)
            (store_data py a)) (store_next py y)) (store_prev py z)))) :=
  @generic_dllseg_head_neq_destruct_tail

theorem signature_generic_dllseg_head_neq_destruct_tail' :
    (R : Facade.Context.{0, 0}) → {A : Type} →
    (store_data : Int → A → R.expr) →
    (store_next store_prev : Int → Int → R.expr) →
    ∀ (x y px py : Int) (l : List A)
    (hpxpy : px ≠ py),
    R.derivable1 (generic_dllseg R store_data store_next store_prev x y px py l)
      (R.exp Int fun z => R.exp (List A) fun rest => R.exp A fun a =>
        R.andp (R.coq_prop (py ≠ 0)) (R.andp (R.coq_prop (l = rest ++ [a]))
          (R.sepcon (R.sepcon (R.sepcon
            (generic_dllseg R store_data store_next store_prev x py px z rest)
            (store_data py a)) (store_next py y)) (store_prev py z)))) :=
  @generic_dllseg_head_neq_destruct_tail'

theorem signature_generic_dll_zero :
    (R : Facade.Context.{0, 0}) → {A : Type} →
    (store_data : Int → A → R.expr) →
    (store_next store_prev : Int → Int → R.expr) →
    ∀ (x prev : Int) (l : List A) (hx : x = 0),
    R.derivable1 (generic_dlistrep R store_data store_next store_prev x prev l)
      (R.andp (R.coq_prop (l = [])) R.emp) :=
  @generic_dll_zero

theorem signature_generic_dll_not_zero :
    (R : Facade.Context.{0, 0}) → {A : Type} →
    (store_data : Int → A → R.expr) →
    (store_next store_prev : Int → Int → R.expr) →
    ∀ (x prev : Int) (l : List A) (hx : x ≠ 0),
    R.derivable1 (generic_dlistrep R store_data store_next store_prev x prev l)
      (R.exp Int fun y => R.exp A fun a => R.exp (List A) fun rest =>
        R.andp (R.coq_prop (l = a :: rest))
          (R.sepcon (R.sepcon (R.sepcon (store_data x a) (store_next x y))
            (store_prev x prev))
            (generic_dlistrep R store_data store_next store_prev y x rest))) :=
  @generic_dll_not_zero

theorem signature_generic_dllseg_dlistrep :
    (R : Facade.Context.{0, 0}) → {A : Type} →
    (store_data : Int → A → R.expr) →
    (store_next store_prev : Int → Int → R.expr) →
    ∀ (x y px py : Int) (l1 l2 : List A),
    R.derivable1
      (R.sepcon (generic_dllseg R store_data store_next store_prev x y px py l1)
        (generic_dlistrep R store_data store_next store_prev y py l2))
      (generic_dlistrep R store_data store_next store_prev x px (l1 ++ l2)) :=
  @generic_dllseg_dlistrep

section GenericEquations

variable (R : Facade.Context.{0, 0}) {A : Type}
variable (data : Int → A → R.expr) (next prev : Int → Int → R.expr)

theorem empty_list (x px : Int) :
    generic_dlistrep R data next prev x px [] =
      R.andp (R.coq_prop (x = 0)) R.emp := rfl

theorem empty_segment (x y px py : Int) :
    generic_dllseg R data next prev x y px py [] =
      R.andp (R.coq_prop (x = y)) (R.andp (R.coq_prop (px = py)) R.emp) := rfl

theorem segment_cons (x y px py : Int) (a : A) (rest : List A) :
    generic_dllseg R data next prev x y px py (a :: rest) =
      R.andp (R.coq_prop (x ≠ 0)) (R.exp Int fun z =>
        R.sepcon (R.sepcon (R.sepcon (data x a) (next x z)) (prev x px))
          (generic_dllseg R data next prev z y x py rest)) := rfl

theorem queue_equation (head tail : Int → Int → R.expr) (x : Int) (l : List A) :
    generic_store_queue R data next prev head tail x l =
      R.exp Int (fun h => R.exp Int fun t =>
        R.sepcon (R.sepcon (head x h) (tail x t))
          (generic_dllseg R data next prev h 0 0 t l)) := rfl

end GenericEquations

section StringPayload

variable (R : Facade.Context.{0, 0})
variable (data : Int → String → R.expr) (next prev : Int → Int → R.expr)

theorem string_singleton (x px nx : Int) (hx : x ≠ 0) :
    R.derivable1 (R.sepcon (R.sepcon (data x "payload") (next x nx)) (prev x px))
      (generic_dllseg R data next prev x nx px x ["payload"]) :=
  generic_dllseg_len1 R data next prev x px nx "payload" hx

theorem string_concat (x y z px py pz : Int) :
    R.derivable1
      (R.sepcon (generic_dllseg R data next prev x y px py ["left"])
        (generic_dllseg R data next prev y z py pz ["right"]))
      (generic_dllseg R data next prev x z px pz ["left", "right"]) :=
  generic_dllseg_dllseg R data next prev x y z px py pz ["left"] ["right"]

-- x=y does not imply emptiness. The predecessor-endpoint variant permits
-- splitting a nonempty segment whose forward endpoints happen to agree.
theorem same_endpoint_tail (x px : Int) (hx : x ≠ 0) (hpx : px ≠ x) :
    R.derivable1
      (R.sepcon (R.sepcon (data x "payload") (next x x)) (prev x px))
      (R.exp Int fun z => R.exp (List String) fun rest => R.exp String fun a =>
        R.andp (R.coq_prop (x ≠ 0)) (R.andp (R.coq_prop (["payload"] = rest ++ [a]))
          (R.sepcon (R.sepcon (R.sepcon
            (generic_dllseg R data next prev x x px z rest) (data x a))
            (next x x)) (prev x z)))) :=
  R.derivable1_trans _ _ _
    (generic_dllseg_len1 R data next prev x px x "payload" hx)
    (generic_dllseg_head_neq_destruct_tail' R data next prev x x px x ["payload"] hpx)

end StringPayload

-- This local model tests the second endpoint constraint independently of any
-- C memory model or layout; the empty heap is inhabited.
theorem mismatched_prev_is_not_empty :
    ¬ generic_dllseg Facade.Smoke.Ctx
      (fun (_ : Int) (_ : String) => Facade.Smoke.Ctx.emp)
      (fun _ _ => Facade.Smoke.Ctx.emp) (fun _ _ => Facade.Smoke.Ctx.emp)
      4 4 1 2 [] PUnit.unit := by
  intro h
  exact (by decide : (1 : Int) ≠ 2) h.2.1

end GenericDllPredTests

run_cmd do
  let definitions := #[``generic_dlistrep, ``generic_dllseg, ``generic_store_queue]
  let theoremNames := #[
    ``generic_dllseg_len1,
    ``generic_dllseg_dllseg,
    ``generic_dllseg_head_zero,
    ``generic_dllseg_head_neq,
    ``generic_dllseg_head_neq_destruct_tail_aux,
    ``generic_dllseg_head_neq_destruct_tail,
    ``generic_dllseg_head_neq_destruct_tail',
    ``generic_dll_zero,
    ``generic_dll_not_zero,
    ``generic_dllseg_dlistrep]
  let signatureNames := #[
    ``GenericDllPredTests.signature_generic_dllseg_len1,
    ``GenericDllPredTests.signature_generic_dllseg_dllseg,
    ``GenericDllPredTests.signature_generic_dllseg_head_zero,
    ``GenericDllPredTests.signature_generic_dllseg_head_neq,
    ``GenericDllPredTests.signature_generic_dllseg_head_neq_destruct_tail_aux,
    ``GenericDllPredTests.signature_generic_dllseg_head_neq_destruct_tail,
    ``GenericDllPredTests.signature_generic_dllseg_head_neq_destruct_tail',
    ``GenericDllPredTests.signature_generic_dll_zero,
    ``GenericDllPredTests.signature_generic_dll_not_zero,
    ``GenericDllPredTests.signature_generic_dllseg_dlistrep]
  let behaviorNames := #[
    ``GenericDllPredTests.empty_list,
    ``GenericDllPredTests.empty_segment,
    ``GenericDllPredTests.segment_cons,
    ``GenericDllPredTests.queue_equation,
    ``GenericDllPredTests.string_singleton,
    ``GenericDllPredTests.string_concat,
    ``GenericDllPredTests.same_endpoint_tail,
    ``GenericDllPredTests.mismatched_prev_is_not_empty]
  let env ← getEnv
  unless behaviorNames.size = 8 && behaviorNames.toList.eraseDups.length = 8 do
    throwError "DLL manifest must contain all eight distinct equation/behavior theorems"
  unless theoremNames.size = 10 && theoremNames.toList.eraseDups.length = 10 &&
      signatureNames.size = 10 && signatureNames.toList.eraseDups.length = 10 do
    throwError "DLL manifest must contain all ten distinct source and signature theorems"
  for name in definitions do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing DLL definition: {name}"
  for name in theoremNames ++ signatureNames ++ behaviorNames do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing DLL theorem/signature: {name}"
  for name in #[``GenericDllPredTests.signature_dlistrep,
      ``GenericDllPredTests.signature_dllseg, ``GenericDllPredTests.signature_store_queue] do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing complete DLL definition signature: {name}"
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    let isSource := (`SimpleC.SL.PredModule.GenericDllPredSig).isPrefixOf publicName
    let isTest := (`GenericDllPredTests).isPrefixOf publicName
    if isSource || isTest then
      if isSource then sourceCount := sourceCount + 1
      if isTest then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "DLL source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 15 && testCount ≥ 21 do
    throwError "incomplete generic DLL audit: source={sourceCount}, tests={testCount}"
  logInfo m!"Generic DLL: three definitions, ten complete lemma signatures; {sourceCount} source/private and {testCount} test declarations checked without source axioms or sorryAx"
