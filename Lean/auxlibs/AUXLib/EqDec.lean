import Std.Tactic
import AUXLib.Decision
import AUXLib.Morphisms
import AUXLib.Idents
import AUXLib.Compatibility.Vector

namespace AUXLib

universe u

abbrev EqDec (A : Type u) (R : A → A → Prop := Eq) [Equivalence R] := DecidableRel R

instance eqdec_as_decision {A : Type u} {R : A → A → Prop}
    [Equivalence R] [eqd : EqDec A R] (x y : A) : Decision (R x y) :=
  eqd x y

def equiv_decb {A : Type u} [EqDec A] (x y : A) : Bool :=
  Decidable.decide (x = y)

def equiv_decb_true_eq {A : Type u} [eqd : EqDec A] (x y : A) :
    equiv_decb x y = true -> x = y := by
  simp [equiv_decb]

def eq_equiv_decb_true {A : Type u} [eqd : EqDec A] (x y : A) :
    x = y -> equiv_decb x y = true := by
  simp [equiv_decb]

def equiv_decb_false_neq {A : Type u} [eqd : EqDec A] (x y : A) :
    equiv_decb x y = false -> x ≠ y := by
  simp [equiv_decb]

def neq_equiv_decb_false {A : Type u} [eqd : EqDec A] (x y : A) :
    x ≠ y -> equiv_decb x y = false := by
  simp [equiv_decb]

instance option_eqdec {A : Type u} [eqd : EqDec A] : EqDec (Option A) :=
  inferInstance

instance Z_eqdec : EqDec Int := inferInstance
instance Pos_eqdec : EqDec positive := inferInstance
instance ident_eqdec : EqDec ident := Pos_eqdec
instance fin_eqdec {n : Nat} : EqDec (CoqFin.t n) := inferInstance
instance vector_eqdec {A : Type u} [eqd : EqDec A] {n : Nat} :
    EqDec (CoqVector.t A n) := inferInstance

def eq_proofs_unicity_on {A : Type u} {x : A}
    (eq_dec : ∀ y, Decidable (x = y)) {y : A} (p1 p2 : x = y) : p1 = p2 :=
  match eq_dec y with
  | .isTrue _ => Subsingleton.elim _ _
  | .isFalse h => False.elim (h p1)

def trans_sym_eq {A : Type u} {x y : A} (h : x = y) :
    (h.symm.trans h) = rfl := Subsingleton.elim _ _

def nu_left_inv_on {A : Type u} {x : A} (eq_dec : ∀ y, Decidable (x = y))
    {y : A} (h : x = y) :
    (let nu := fun (z : A) (p : x = z) =>
      match eq_dec z with
      | .isTrue e => e
      | .isFalse ne => False.elim (ne p)
     (nu x rfl).symm.trans (nu y h)) = h := Subsingleton.elim _ _

def K_dec_on {A : Type u} {x : A} (eq_dec : ∀ y, Decidable (x = y))
    (P : x = x → Sort v) (H : P rfl) (p : x = x) : P p := by
  have hp := eq_proofs_unicity_on eq_dec rfl p
  cases hp
  exact H

def UIP_eqdec {A : Type u} [eqd : EqDec A] {x y : A} (p1 p2 : x = y) :
    p1 = p2 := eq_proofs_unicity_on (eqd x) p1 p2

theorem equiv_dec_refl {A : Type u} [eqd : EqDec A] (x : A) :
    eqd x x = Decidable.isTrue rfl := by
  cases eqd x x with
  | isTrue h => rfl
  | isFalse h => exact (h rfl).elim

def inj_pair2_eqdec {A : Type u} [eqd : EqDec A] {P : A → Type v}
    {p : A} {x y : P p} (h : Sigma.mk p x = Sigma.mk p y) : x = y := by
  have hp := UIP_eqdec (eqd := eqd) (Sigma.mk.inj h).1 rfl
  cases hp
  exact eq_of_heq (Sigma.mk.inj h).2

instance sigT_eqdec {A : Type u} {P : A → Type v}
    [EqDec A] [∀ x, EqDec (P x)] : EqDec (Sigma P) := by
  intro ⟨a, x⟩ ⟨b, y⟩
  by_cases h : a = b
  · subst b
    exact if e : x = y then .isTrue (by cases e; rfl)
      else .isFalse (fun e' => e (inj_pair2_eqdec e'))
  · exact .isFalse (fun e => h (congrArg Sigma.fst e))

end AUXLib
