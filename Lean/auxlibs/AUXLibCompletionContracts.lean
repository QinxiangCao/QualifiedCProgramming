import AUXLib.Vec
import AUXLib.MonotonicList
import Lean

open Lean Meta Elab Command Term AUXLib

universe u v w
set_option linter.unusedVariables false

private partial def completionBinders (actual expected : Expr) : MetaM Unit := do
  match actual.consumeMData, expected.consumeMData with
  | .forallE n a b bi, .forallE _ c d di =>
      unless bi == di do throwError "binder kind mismatch at {n}"
      completionBinders a c
      withLocalDecl n bi a fun x => completionBinders (b.instantiate1 x) (d.instantiate1 x)
  | .app f a, .app g b => completionBinders f g; completionBinders a b
  | _, _ => pure ()

elab "check_completion_type " decl:ident " : " expected:term : command => do
  liftTermElabM do
    let actual ← elabTerm (← `(@$decl)) none
    let actualTy ← inferType actual
    let ty ← elabType expected
    unless ← isDefEq actualTy ty do throwError "API type mismatch: {decl}"
    completionBinders (← instantiateMVars actualTy) (← instantiateMVars ty)
  elabCommand (← `(example : $expected := @$decl))

check_completion_type andb_true_left_true : ∀ {b1 b2 : Bool}, (b1 && b2) = true → b1 = true
check_completion_type andb_true_right_true : ∀ {b1 b2 : Bool}, (b1 && b2) = true → b2 = true
check_completion_type equiv_decb_true_eq : ∀ {A : Type u} [EqDec A] (x y : A), equiv_decb x y = true → x = y
check_completion_type eq_equiv_decb_true : ∀ {A : Type u} [EqDec A] (x y : A), x = y → equiv_decb x y = true
check_completion_type equiv_decb_false_neq : ∀ {A : Type u} [EqDec A] (x y : A), equiv_decb x y = false → x ≠ y
check_completion_type neq_equiv_decb_false : ∀ {A : Type u} [EqDec A] (x y : A), x ≠ y → equiv_decb x y = false
check_completion_type eq_proofs_unicity_on : ∀ {A : Type u} {x : A},
  (∀ y, Decidable (x = y)) → ∀ {y : A} (p1 p2 : x = y), p1 = p2
check_completion_type K_dec_on : ∀ {A : Type u} {x : A},
  (∀ y, Decidable (x = y)) → ∀ (P : x = x → Type v), P rfl → ∀ p, P p
check_completion_type UIP_eqdec : ∀ {A : Type u} [EqDec A] {x y : A} (p1 p2 : x = y), p1 = p2
check_completion_type equiv_dec_refl : ∀ {A : Type u} [eqd : EqDec A] (x : A), eqd x x = .isTrue rfl
check_completion_type inj_pair2_eqdec : ∀ {A : Type u} [EqDec A] {P : A → Type v}
  {p : A} {x y : P p}, Sigma.mk p x = Sigma.mk p y → x = y

check_completion_type vapp : ∀ {A : Type u} {n p : Nat}, vec A n → vec A p → vec A (n + p)
check_completion_type vmap : ∀ {A : Type u} {B : Type v}, (A → B) → ∀ {n}, vec A n → vec B n
check_completion_type vec_0_inv : ∀ {A : Type u} (P : vec A 0 → Type v), P vnil → ∀ xs, P xs
check_completion_type vec_S_inv : ∀ {A : Type u} {n} (P : vec A (n + 1) → Type v),
  (∀ x xs, P (vcons x xs)) → ∀ xs, P xs
check_completion_type vec_rect2 : ∀ {A : Type u} {B : Type v}
  (P : ∀ n, vec A n → vec B n → Type w), P 0 vnil vnil →
  (∀ n (xs : vec A n) (ys : vec B n), P n xs ys →
    ∀ a b, P (n + 1) (vcons a xs) (vcons b ys)) →
  ∀ {n} (xs : vec A n) (ys : vec B n), P n xs ys
check_completion_type vcons_inj_1 : ∀ {A : Type u} {n} (x y : A) (v w : vec A n),
  vcons x v = vcons y w → x = y
check_completion_type vcons_inj_2 : ∀ {A : Type u} {n} (x y : A) (v w : vec A n),
  vcons x v = vcons y w → v = w
check_completion_type nth_map : ∀ {A : Type u} {B : Type v} (f : A → B) {n}
  (xs : vec A n) (i : CoqFin.t n), CoqVector.nth (vmap f xs) i = f (CoqVector.nth xs i)
check_completion_type vexistsb_app : ∀ {A : Type u} (f : A → Bool) {n1} (l1 : vec A n1)
  {n2} (l2 : vec A n2), vexistsb f (vapp l1 l2) = (vexistsb f l1 || vexistsb f l2)
check_completion_type vforallb_app : ∀ {A : Type u} (f : A → Bool) {n1} (l1 : vec A n1)
  {n2} (l2 : vec A n2), vforallb f (vapp l1 l2) = (vforallb f l1 && vforallb f l2)
check_completion_type find_some : ∀ {A : Type u} (f : A → Bool) {n} (l : vec A n) (x : A),
  AUXLib.find f l = some x → CoqVector.In x l ∧ f x = true
check_completion_type find_none : ∀ {A : Type u} (f : A → Bool) {n} (l : vec A n),
  AUXLib.find f l = none → ∀ x, CoqVector.In x l → f x = false

check_completion_type Forall_Znth : ∀ {A : Type u} (P : A → Prop) (d : A) (l : List A),
  Forall P l ↔ ∀ i, 0 ≤ i ∧ i < Zlength l → P (Znth i l d)
check_completion_type adj_pairs_weak : ∀ (R : Int → Int → Prop) (l : List Int),
  (∀ x, R x x) → (∀ x y z, R x y → R y z → R x z) →
  (∀ i, 0 ≤ i → i + 1 < Zlength l → R (Znth i l 0) (Znth (i + 1) l 0)) →
  ∀ i j, 0 ≤ i → i ≤ j → j < Zlength l → R (Znth i l 0) (Znth j l 0)
check_completion_type adj_pairs_strict : ∀ (R : Int → Int → Prop) (l : List Int),
  (∀ x y z, R x y → R y z → R x z) →
  (∀ i, 0 ≤ i → i + 1 < Zlength l → R (Znth i l 0) (Znth (i + 1) l 0)) →
  ∀ i j, 0 ≤ i → i < j → j < Zlength l → R (Znth i l 0) (Znth j l 0)
check_completion_type mono_chain_nil : ∀ (R : Int → Int → Prop), mono_chain R []
check_completion_type mono_chain_cons : ∀ (R : Int → Int → Prop) (x : Int) (l : List Int),
  mono_chain R l → Forall (R x) l → mono_chain R (x :: l)
check_completion_type mono_chain_app : ∀ (R : Int → Int → Prop) (l1 l2 : List Int),
  mono_chain R (l1 ++ l2) ↔ mono_chain R l1 ∧ mono_chain R l2 ∧
    ∀ a b, AUXLib.In a l1 → AUXLib.In b l2 → R a b

-- Source-level reduction contracts, independent of theorem proof scripts.
example (l : List Int) : mono_inc l =
    (∀ i j, 0 ≤ i → i < j → j < Zlength l → Znth i l 0 < Znth j l 0) := rfl
example (l : List Int) : mono_nondec l =
    (∀ i j, 0 ≤ i → i ≤ j → j < Zlength l → Znth i l 0 ≤ Znth j l 0) := rfl
example (l : List Int) : mono_dec l =
    (∀ i j, 0 ≤ i → i < j → j < Zlength l → Znth i l 0 > Znth j l 0) := rfl
example (l : List Int) : mono_noninc l =
    (∀ i j, 0 ≤ i → i ≤ j → j < Zlength l → Znth i l 0 ≥ Znth j l 0) := rfl

open Lean Meta Elab Command in
run_elab do
  let simpSet ← Meta.getSimpTheorems
  for name in #[``equiv_decb_true_eq, ``eq_equiv_decb_true,
      ``equiv_decb_false_neq, ``neq_equiv_decb_false,
      ``mono_inc_nil, ``mono_chain_app, ``vexistsb_app, ``nth_map] do
    if simpSet.lemmaNames.contains (.decl name) then
      throwError "source-absent global simp attribute: {name}"
