import Init

/-! Coq Init.Specif proof-carrying sums. -/
namespace AUXLib
universe u

/-- Computational two-way proof object corresponding to Coq's `sumbool`. -/
inductive Sumbool (P Q : Prop) : Type where
  | left (h : P)
  | right (h : Q)

inductive sumor (A : Type u) (B : Prop) : Type u where
  | inleft : A → sumor A B
  | inright : B → sumor A B

end AUXLib
