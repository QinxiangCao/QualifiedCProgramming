import Init

/-! Constructor-based source defaults not registered by Lean's standard library.
The class itself is Lean's standard `Inhabited`; no replacement is introduced. -/
namespace AUXLib

-- Rocq's Defaults.inhabited_sum fixes the left constructor. Lean provides
-- this dictionary as a definition, but deliberately does not register it.
instance (priority := low) inhabited_sum {A : Type u} {B : Type v} [Inhabited A] : Inhabited (Sum A B) :=
  Sum.inhabitedLeft

end AUXLib
