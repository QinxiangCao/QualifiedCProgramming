import AUXLib.OrdersDecFact

namespace SimpleC.SL.PredModule

universe u v

/-- Coq `StrictOrder`: irreflexivity and transitivity, without an ambient order instance. -/
structure BstStrictOrder {α : Type u} (lt : α → α → Prop) : Prop where
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z

/-- Coq `CompareSpec`, using Lean's actual three-constructor `Ordering`.
Unlike CompCert's six-way comparison opcode, these are comparison results. -/
inductive BstCompareSpec (eq lt gt : Prop) : Ordering → Prop where
  | eq (h : eq) : BstCompareSpec eq lt gt .eq
  | lt (h : lt) : BstCompareSpec eq lt gt .lt
  | gt (h : gt) : BstCompareSpec eq lt gt .gt

/-- Source: Coq PredModule/BstPred.v, BstKeyValueSig. Native-Eq compatibility
is derived below instead of storing a redundant Proper proof field. -/
structure BstKeyValueSig where
  key : Type u
  value : Type v
  key_lt : key → key → Prop
  key_lt_strorder : BstStrictOrder key_lt
  key_compare : key → key → Ordering
  key_compare_spec : ∀ x y,
    BstCompareSpec (x = y) (key_lt x y) (key_lt y x) (key_compare x y)
  key_eq_dec : DecidableEq key
  key_le : key → key → Prop
  key_le_lteq : ∀ x y, key_le x y ↔ key_lt x y ∨ x = y
  value_eq_dec : DecidableEq value

namespace BstKeyValueSig

variable (KV : BstKeyValueSig.{u, v})

theorem key_lt_compat (x x' y y' : KV.key) (hx : x = x') (hy : y = y') :
    KV.key_lt x y ↔ KV.key_lt x' y' := by
  cases hx
  cases hy
  rfl

theorem key_lt_asymm {x y : KV.key} (h : KV.key_lt x y) : ¬ KV.key_lt y x := by
  intro h'
  exact KV.key_lt_strorder.irrefl x (KV.key_lt_strorder.trans h h')

theorem key_trichotomy (x y : KV.key) :
    KV.key_lt x y ∨ x = y ∨ KV.key_lt y x := by
  have hs := KV.key_compare_spec x y
  cases hcmp : KV.key_compare x y with
  | lt =>
      rw [hcmp] at hs
      cases hs with | lt h => exact Or.inl h
  | eq =>
      rw [hcmp] at hs
      cases hs with | eq h => exact Or.inr (Or.inl h)
  | gt =>
      rw [hcmp] at hs
      cases hs with | gt h => exact Or.inr (Or.inr h)

-- Deliberately ordinary definitions, NOT global instances. A consumer selects
-- one KV with letI/local instance, including when one carrier has two orders.
def ltInstance : LT KV.key := ⟨KV.key_lt⟩
def leInstance : LE KV.key := ⟨KV.key_le⟩

def decidableSetoid : AUXLib.DecidableSetoid KV.key :=
  @AUXLib.DecidableSetoid.ofEq KV.key KV.key_eq_dec

theorem setoid_eq (x y : KV.key) : (KV.decidableSetoid).eqv x y ↔ x = y := Iff.rfl

def decidableLT : @DecidableLT KV.key KV.ltInstance := fun x y =>
  match hcmp : KV.key_compare x y with
  | .lt => .isTrue (by
      have hs := KV.key_compare_spec x y
      rw [hcmp] at hs
      cases hs with | lt h => exact h)
  | .eq => .isFalse (by
      have hs := KV.key_compare_spec x y
      rw [hcmp] at hs
      cases hs with
      | eq h =>
          cases h
          exact KV.key_lt_strorder.irrefl x)
  | .gt => .isFalse (by
      have hs := KV.key_compare_spec x y
      rw [hcmp] at hs
      cases hs with | gt h => exact KV.key_lt_asymm h)

end BstKeyValueSig

/-- Source BstZKeyValue: mathematical integers for both key and value.
The comparison has the same lt/eq/gt cases as Coq Z.compare; no C range is imposed. -/
abbrev BstZKeyValue : BstKeyValueSig where
  key := Int
  value := Int
  key_lt := (· < ·)
  key_lt_strorder := ⟨fun _ h => by omega, fun h h' => by omega⟩
  key_compare := fun x y => if x < y then .lt else if x = y then .eq else .gt
  key_compare_spec := by
    intro x y
    split
    · exact .lt (by assumption)
    · split
      · exact .eq (by assumption)
      · exact .gt (by omega)
  key_eq_dec := inferInstance
  key_le := (· ≤ ·)
  key_le_lteq := by intros; omega
  value_eq_dec := inferInstance

end SimpleC.SL.PredModule
