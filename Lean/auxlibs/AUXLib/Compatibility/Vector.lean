import Std.Tactic

/-! The standard Coq Fin/Vector dependency slice. This is not an AUXLib source file. -/

namespace AUXLib.CoqFin

inductive t : Nat → Type where
  | F1 {n} : t (n + 1)
  | FS {n} : t n → t (n + 1)
  deriving DecidableEq

export t (F1 FS)

def case0 (P : t 0 → Sort u) (i : t 0) : P i := nomatch i

end AUXLib.CoqFin

namespace AUXLib.CoqVector

inductive t (A : Type u) : Nat → Type u where
  | nil : t A 0
  | cons (head : A) {n : Nat} (tail : t A n) : t A (n + 1)
  deriving DecidableEq

export t (nil cons)

def case0 {A : Type u} (P : t A 0 → Sort v) (h : P .nil) (xs : t A 0) : P xs :=
  match xs with | .nil => h

def caseS {A : Type u} {n} (P : t A (n + 1) → Sort v)
    (h : ∀ x xs, P (.cons x xs)) (xs : t A (n + 1)) : P xs :=
  match xs with | .cons x xs => h x xs

def rect2 {A : Type u} {B : Type v}
    (P : ∀ n, t A n → t B n → Sort w) (base : P 0 .nil .nil)
    (step : ∀ n (xs : t A n) (ys : t B n), P n xs ys →
      ∀ a b, P (n + 1) (.cons a xs) (.cons b ys)) :
    ∀ {n} (xs : t A n) (ys : t B n), P n xs ys
  | _, .nil, .nil => base
  | _, .cons a xs, .cons b ys => step _ xs ys (rect2 P base step xs ys) a b

def map {A : Type u} {B : Type v} (f : A → B) : ∀ {n}, t A n → t B n
  | _, .nil => .nil
  | _, .cons x xs => .cons (f x) (map f xs)

def nth {A : Type u} : ∀ {n}, t A n → CoqFin.t n → A
  | _, .cons x _, .F1 => x
  | _, .cons _ xs, .FS i => nth xs i

def cast {A : Type u} {n m} (h : n = m) (xs : t A n) : t A m := h ▸ xs

theorem cast_cast {A : Type u} {n m k} (h : n = m) (h' : m = k) (xs : t A n) :
    cast h' (cast h xs) = cast (h.trans h') xs := by cases h; cases h'; rfl

theorem cast_self {A : Type u} {n} (h : n = n) (xs : t A n) : cast h xs = xs := rfl

theorem cast_cons {A : Type u} {n m} (h : n + 1 = m + 1) (x : A) (xs : t A n) :
    cast h (.cons x xs) = .cons x (cast (Nat.succ.inj h) xs) := by
  have hn := Nat.succ.inj h
  cases hn
  rfl

def cast_elim {A : Type u} {n m} (h : n = m) (P : t A n → Sort v)
    (step : ∀ xs : t A m, P (cast h.symm xs)) (xs : t A n) : P xs := by
  cases h
  exact step xs

def append {A : Type u} : ∀ {n p}, t A n → t A p → t A (n + p)
  | 0, _, .nil, ys => cast (Nat.zero_add _).symm ys
  | _ + 1, _, .cons x xs, ys => cast (Nat.succ_add _ _).symm (.cons x (append xs ys))

inductive In {A : Type u} (x : A) : ∀ {n}, t A n → Prop where
  | In_cons_hd {n} (xs : t A n) : In x (.cons x xs)
  | In_cons_tl {n} (y : A) (xs : t A n) : In x xs → In x (.cons y xs)

def cons_inj {A : Type u} {a b : A} {n} {xs ys : t A n}
    (h : t.cons a xs = t.cons b ys) : a = b ∧ xs = ys := by
  cases h; exact ⟨rfl, rfl⟩

end AUXLib.CoqVector
