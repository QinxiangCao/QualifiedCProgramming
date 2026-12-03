/-! Coq.Lists.List predicate shared by Decision and ListLib. -/
namespace AUXLib

inductive Forall {A : Type u} (P : A -> Prop) : List A -> Prop where
  | nil : Forall P []
  | cons {x xs} : P x -> Forall P xs -> Forall P (x :: xs)

end AUXLib
