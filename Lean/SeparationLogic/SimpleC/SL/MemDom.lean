import SimpleC.SL.Mem
import AUXLib.Decision
import SetsClass.SetsClass_AxiomFree

namespace SimpleC.SL.MemDom

open AUXLib SimpleC.SL.Mem
open scoped SetsNotation

namespace ZInterval

def Ico (lo hi : Int) (p : Int) : Prop := lo ≤ p ∧ p < hi

theorem Ico_union_Ico (lo mid hi : Int) (h : lo ≤ mid ∧ mid ≤ hi) :
    Ico lo mid ∪ Ico mid hi ≃ₛ Ico lo hi := by
  intro p
  change ((lo ≤ p ∧ p < mid) ∨ (mid ≤ p ∧ p < hi)) ↔ lo ≤ p ∧ p < hi
  omega

theorem Ico_singleton (lo : Int) : Ico lo (lo + 1) ≃ₛ Sets.singleton lo := by
  intro p
  change (lo ≤ p ∧ p < lo + 1) ↔ _
  unfold Sets.singleton
  omega

theorem Ico_empty (lo hi : Int) (h : hi ≤ lo) : Ico lo hi ≃ₛ Sets.empty := by
  intro p
  change (lo ≤ p ∧ p < hi) ↔ False
  exact ⟨fun ⟨_, _⟩ => by omega, False.elim⟩

def Ico_dec (lo hi p : Int) : Decision (Ico lo hi p) :=
  if hl : lo ≤ p then
    if hh : p < hi then .left ⟨hl, hh⟩ else .right fun h => hh h.2
  else if p < hi then .right fun h => hl h.1 else .right fun h => hl h.1

end ZInterval

def mem_dom (m : mem) (p : addr) : Prop := m p ≠ Noperm
def mem_pred_dom (P : mem → Prop) (D : addr → Prop) : Prop :=
  ∀ m, P m → mem_dom m ≃ₛ D
def mem_overwrite_on (D : addr → Prop) (f : mem → mem) : Prop :=
  (∀ m p, ¬ D p → f m p = m p) ∧ (∀ m₁ m₂ p, D p → f m₁ p = f m₂ p)

instance mem_pred_dom_congr : Proper (Sets.equiv ==> Sets.equiv ==> Iff) mem_pred_dom where
  proper := by
    intro P Q h D E he
    exact ⟨fun hp m hq p => (hp m ((h m).mpr hq) p).trans (he p),
      fun hq m hp p => (hq m ((h m).mp hp) p).trans (he p).symm⟩

instance mem_overwrite_on_congr : Proper (Sets.equiv ==> Eq ==> Iff) mem_overwrite_on where
  proper := by
    intro D E he f g hfg
    subst g
    have h : D = E := funext fun p => propext (he p)
    rw [h]

theorem in_mem_dom (m : mem) (p : addr) : mem_dom m p ↔ m p ≠ Noperm := Iff.rfl

theorem notin_mem_dom (m : mem) (p : addr) : ¬ mem_dom m p ↔ m p = Noperm := by
  cases h : m p <;> simp [mem_dom, h]

theorem mem_join_dom (m₁ m₂ m : mem) (hj : mem_join m₁ m₂ m) :
    mem_dom m ≃ₛ mem_dom m₁ ∪ mem_dom m₂ := by
  intro p
  change m p ≠ Noperm ↔ m₁ p ≠ Noperm ∨ m₂ p ≠ Noperm
  have h := (mem_join_iff ..).mp hj p
  cases e₁ : m₁ p <;> cases e₂ : m₂ p <;> cases e : m p <;> simp_all

theorem mem_join_dom_disjoint (m₁ m₂ m : mem) (hj : mem_join m₁ m₂ m) :
    mem_dom m₁ ∩ mem_dom m₂ ≃ₛ Sets.empty := by
  intro p
  change (m₁ p ≠ Noperm ∧ m₂ p ≠ Noperm) ↔ False
  have h := (mem_join_iff ..).mp hj p
  cases e₁ : m₁ p <;> cases e₂ : m₂ p <;> cases e : m p <;> simp_all

theorem mem_overwrite_on_emptyset (f : mem → mem) :
    mem_overwrite_on Sets.empty f ↔ ∀ m p, f m p = m p :=
  ⟨fun h m p => h.1 m p id, fun h => ⟨fun m p _ => h m p, fun _ _ _ h => h.elim⟩⟩

theorem mem_overwrite_ext (D : addr → Prop) (f : mem → mem) (m₁ m₂ : mem)
    (D_dec : ∀ p, Decision (D p)) (h : mem_overwrite_on D f)
    (heq : ∀ p, ¬ D p → m₁ p = m₂ p) : f m₁ = f m₂ := by
  funext p
  cases D_dec p with
  | left hin => exact h.2 _ _ _ hin
  | right hout => rw [h.1 _ _ hout, h.1 _ _ hout, heq _ hout]

theorem mem_overwrite_empty_ext (D : addr → Prop) (f : mem → mem) (m : mem)
    (D_dec : ∀ p, Decision (D p)) (h : mem_overwrite_on D f) (hd : mem_dom m ⊆ D) :
    f m = f empty_mem :=
  mem_overwrite_ext D f m empty_mem D_dec h (fun p hout =>
    (notin_mem_dom m p).mp fun hp => hout (hd p hp))

theorem mem_join_overwrite_left (D : addr → Prop) (f : mem → mem) (m₁ m₂ m : mem)
    (D_dec : ∀ p, Decision (D p)) (h : mem_overwrite_on D f) (hd : D ⊆ mem_dom m₁)
    (hj : mem_join m₁ m₂ m) : mem_join (f m₁) m₂ (f m) := by
  apply (mem_join_iff ..).mpr
  intro p
  cases D_dec p with
  | left hin =>
    have he : m₂ p = Noperm := (notin_mem_dom ..).mp fun hp =>
      (mem_join_dom_disjoint m₁ m₂ m hj p).mp ⟨hd p hin, hp⟩
    rw [he, h.2 m₁ m p hin]
    cases f m p <;> trivial
  | right hout =>
    rw [h.1 _ _ hout, h.1 _ _ hout]
    exact (mem_join_iff ..).mp hj p

theorem mem_join_overwrite_right (D : addr → Prop) (f : mem → mem) (m₁ m₂ m : mem)
    (D_dec : ∀ p, Decision (D p)) (h : mem_overwrite_on D f) (hd : D ⊆ mem_dom m₂)
    (hj : mem_join m₁ m₂ m) : mem_join m₁ (f m₂) (f m) :=
  mem_join_comm (mem_join_overwrite_left D f m₂ m₁ m D_dec h hd (mem_join_comm hj))

theorem mem_join_overwrite_Ico_left (lo hi : Int) (f : mem → mem) (m₁ m₂ m : mem) :
    mem_overwrite_on (ZInterval.Ico lo hi) f → ZInterval.Ico lo hi ⊆ mem_dom m₁ →
    mem_join m₁ m₂ m → mem_join (f m₁) m₂ (f m) :=
  mem_join_overwrite_left (ZInterval.Ico lo hi) f m₁ m₂ m (ZInterval.Ico_dec lo hi)
theorem mem_join_overwrite_Ico_right (lo hi : Int) (f : mem → mem) (m₁ m₂ m : mem) :
    mem_overwrite_on (ZInterval.Ico lo hi) f → ZInterval.Ico lo hi ⊆ mem_dom m₂ →
    mem_join m₁ m₂ m → mem_join m₁ (f m₂) (f m) :=
  mem_join_overwrite_right (ZInterval.Ico lo hi) f m₁ m₂ m (ZInterval.Ico_dec lo hi)

theorem mem_pred_dom_includes (P : mem → Prop) (D : addr → Prop) (m : mem)
    (h : mem_pred_dom P D) (hp : P m) : D ⊆ mem_dom m :=
  fun p => (h m hp p).mpr

theorem in_mem_pred_dom (P : mem → Prop) (D : addr → Prop) (m : mem) (p : addr)
    (h : mem_pred_dom P D) (hp : P m) (hd : D p) : m p ≠ Noperm := (h m hp p).mpr hd

theorem notin_mem_pred_dom (P : mem → Prop) (D : addr → Prop) (m : mem) (p : addr)
    (h : mem_pred_dom P D) (hp : P m) (hd : ¬ D p) : m p = Noperm :=
  (notin_mem_dom ..).mp fun hm => hd ((h m hp p).mp hm)

theorem mem_domain_eq_iff_dom (m₁ m₂ : mem) :
    mem_domain_eq m₁ m₂ ↔ mem_dom m₁ ≃ₛ mem_dom m₂ := by
  rw [mem_domain_eq_iff]
  exact forall_congr' fun p => ⟨fun h => not_congr h, fun h =>
    (notin_mem_dom m₁ p).symm.trans ((not_congr h).trans (notin_mem_dom m₂ p))⟩

theorem mem_pred_dom_domain_eq (P : mem → Prop) (D : addr → Prop) (m₁ m₂ : mem)
    (h : mem_pred_dom P D) (h₁ : P m₁) (h₂ : P m₂) : mem_domain_eq m₁ m₂ :=
  (mem_domain_eq_iff_dom ..).mpr fun p => (h m₁ h₁ p).trans (h m₂ h₂ p).symm

end SimpleC.SL.MemDom
