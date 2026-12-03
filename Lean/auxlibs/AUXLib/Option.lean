namespace AUXLib

def is_Some {A : Type u} (o : Option A) : Prop := ∃ v, o = some v

theorem is_Some_alt {A : Type u} (o : Option A) :
    is_Some o ↔ (match o with | some _ => True | none => False) := by
  cases o <;> simp [is_Some]

theorem mk_is_Some {A : Type u} (mx : Option A) (x : A) (h : mx = some x) : is_Some mx := ⟨x, h⟩

theorem is_Some_None {A : Type u} : ¬ is_Some (none : Option A) := by simp [is_Some]

end AUXLib
