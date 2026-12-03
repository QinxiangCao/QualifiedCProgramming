import MonadLib.Monad
import FP.SetsFixedpoints
import AUXLib.SetoidRewrite

namespace MonadLib.SetMonad

open AUXLib FP

universe u v w

abbrev M (A : Type u) := A → Prop
abbrev program := M

@[monad_unfold] def bind (A : Type u) (B : Type v) (f : M A) (g : A → M B) : M B :=
  fun b => ∃ a, f a ∧ g a b

@[monad_unfold] def ret (A : Type u) (a : A) : M A := Sets.singleton a

@[monad_unfold] instance set_monad : Monad M where
  bind := bind _ _
  ret := ret _

local notation "bindP" => SetMonad.bind _ _
local notation "retP" => SetMonad.ret _

def Rec {X : Type} [Sets.SETS X] (F : X → X) : X := Lfix F

def choice {A : Type u} (f g : program A) : program A := Sets.union f g

def test (P : Prop) : program Unit := fun _ => P

scoped notation:62 "assume " p:63 => test p

def any (A : Type u) : program A := Sets.full

namespace SetMonadExamples
def arbitrary_even : program Int := bindP (any Int) fun x => retP (2 * x)
def compute_abs (z : Int) : program Int :=
  choice (bindP (test (z ≥ 0)) fun _ => retP z) (bindP (test (z ≤ 0)) fun _ => retP (-z))
def any_prime : program Nat := bindP (any Nat) fun x =>
  bindP (test (¬ ∃ m n : Nat, m > 1 ∧ n > 1 ∧ x = m * n)) fun _ => retP x
end SetMonadExamples

section
variable {A : Type u} {B : Type v} {C : Type w}

theorem bind_union_distr_l (A : Type u) (B : Type v) (f : program A) (g₁ g₂ : A → program B) :
    Sets.equiv (bindP f (Sets.union g₁ g₂)) (Sets.union (bindP f g₁) (bindP f g₂)) := by
  intro b
  constructor
  · rintro ⟨a, h, h₁ | h₂⟩
    · exact Or.inl ⟨a, h, h₁⟩
    · exact Or.inr ⟨a, h, h₂⟩
  · rintro (⟨a, h, h'⟩ | ⟨a, h, h'⟩)
    · exact ⟨a, h, Or.inl h'⟩
    · exact ⟨a, h, Or.inr h'⟩

theorem bind_union_distr_r (A : Type u) (B : Type v) (f₁ f₂ : program A) (g : A → program B) :
    Sets.equiv (bindP (Sets.union f₁ f₂) g) (Sets.union (bindP f₁ g) (bindP f₂ g)) := by
  intro b
  constructor
  · rintro ⟨a, h₁ | h₂, h⟩
    · exact Or.inl ⟨a, h₁, h⟩
    · exact Or.inr ⟨a, h₂, h⟩
  · rintro (⟨a, h, h'⟩ | ⟨a, h, h'⟩)
    · exact ⟨a, Or.inl h, h'⟩
    · exact ⟨a, Or.inr h, h'⟩

theorem bind_choice_equiv (c₀ c₁ : program A) (c₂ : A → program B) :
    Sets.equiv (bindP (choice c₀ c₁) c₂) (choice (bindP c₀ c₂) (bindP c₁ c₂)) :=
  bind_union_distr_r A B c₀ c₁ c₂

theorem bind_indexed_union_distr_l (A : Type u) (B : Type v) (I : Type w) (f : program A) (g : I → A → program B) :
    Sets.equiv (bindP f (Sets.indexed_union g)) (Sets.indexed_union fun i => bindP f (g i)) := by
  intro b
  exact ⟨fun ⟨a, h, i, h'⟩ => ⟨i, a, h, h'⟩, fun ⟨i, a, h, h'⟩ => ⟨a, h, i, h'⟩⟩

theorem bind_indexed_union_distr_r (A : Type u) (B : Type v) (I : Type w) (f : I → program A) (g : A → program B) :
    Sets.equiv (bindP (Sets.indexed_union f) g) (Sets.indexed_union fun i => bindP (f i) g) := by
  intro b
  exact ⟨fun ⟨a, ⟨i, h⟩, h'⟩ => ⟨i, a, h, h'⟩, fun ⟨i, a, h, h'⟩ => ⟨a, ⟨i, h⟩, h'⟩⟩

theorem bind_assoc (A : Type u) (B : Type v) (C : Type w) (f : program A) (g : A → program B) (h : B → program C) :
    Sets.equiv (bindP (bindP f g) h) (bindP f fun a => bindP (g a) h) := by
  intro c
  exact ⟨fun ⟨b, ⟨a, hf, hg⟩, hh⟩ => ⟨a, hf, b, hg, hh⟩,
    fun ⟨a, hf, b, hg, hh⟩ => ⟨b, ⟨a, hf, hg⟩, hh⟩⟩

theorem bind_ret_l (A : Type u) (B : Type v) (a : A) (f : A → program B) : Sets.equiv (bindP (retP a) f) (f a) := by
  intro b
  exact ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨a, rfl, h⟩⟩

theorem bind_ret_r (A : Type u) (f : program A) : Sets.equiv (bindP f retP) f := by
  intro b
  exact ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨b, h, rfl⟩⟩

instance bind_mono (A : Type u) (B : Type v) : Proper (Sets.included ==> Sets.included ==> Sets.included) (@bind A B) :=
  ⟨fun _ _ hf _ _ hg b ⟨a, h, h'⟩ => ⟨a, hf a h, hg a b h'⟩⟩

instance bind_congr (A : Type u) (B : Type v) : Proper (Sets.equiv ==> Sets.equiv ==> Sets.equiv) (@bind A B) := by
  refine ⟨fun _ _ hf _ _ hg b => ⟨?_, ?_⟩⟩
  · exact fun ⟨a, h, h'⟩ => ⟨a, (hf a).mp h, (hg a b).mp h'⟩
  · exact fun ⟨a, h, h'⟩ => ⟨a, (hf a).mpr h, (hg a b).mpr h'⟩

instance choice_equiv_Proper : Proper (Sets.equiv ==> Sets.equiv ==> Sets.equiv) (@choice A) :=
  ⟨fun _ _ hf _ _ hg a => or_congr (hf a) (hg a)⟩

def repeat_break_f (body : A → program (CntOrBrk A B)) (W : A → program B) (a : A) : program B :=
  bindP (body a) fun
    | .by_continue a' => W a'
    | .by_break b => retP b

def «continue» (a : A) : program (CntOrBrk A B) := retP (.by_continue a)
def «break» (b : B) : program (CntOrBrk A B) := retP (.by_break b)

def range_iter_f (hi : Nat) (body : Nat → A → program A) (W : Nat × A → program A) :
    Nat × A → program A :=
  fun (i, a) => choice (bindP (test (i < hi)) fun _ => bindP (body i a) fun a' => W (i + 1, a'))
    (bindP (test (i ≥ hi)) fun _ => retP a)

def range_iter_break_f (hi : Nat) (body : Nat → A → program (CntOrBrk A B))
    (W : Nat × A → program (CntOrBrk A B)) : Nat × A → program (CntOrBrk A B) :=
  fun (i, a) => choice (bindP (test (i < hi)) fun _ => bindP (body i a) fun
      | .by_continue a' => W (i+1, a')
      | .by_break b => «break» b)
    (bindP (test (i ≥ hi)) fun _ => «continue» a)

def list_iter (body : A → B → program B) : List A → B → program B
  | [], b => retP b
  | a :: l, b => bindP (body a b) (list_iter body l)
end

def repeat_break {A B : Type} (body : A → program (CntOrBrk A B)) : A → program B :=
  Rec (repeat_break_f body)

def range_iter {A : Type} (lo hi : Nat) (body : Nat → A → program A) (a : A) : program A :=
  Rec (range_iter_f hi body) (lo, a)

def range_iter_break {A B : Type} (lo hi : Nat) (body : Nat → A → program (CntOrBrk A B))
    (a : A) : program (CntOrBrk A B) := Rec (range_iter_break_f hi body) (lo, a)

namespace SetMonadExamples'
def body_3x1 (x : Int) : program (CntOrBrk Int Int) :=
  choice (bindP (test (x ≤ 1)) fun _ => «break» x)
    (bindP (test (x > 1)) fun _ =>
      choice (bindP (test (∃ k, x = 2*k)) fun _ => «continue» (x/2))
        (bindP (test (∃ k, x = 2*k+1)) fun _ => «continue» (3*x+1)))
def run_3x1 : Int → program Int := repeat_break body_3x1
def body_binary_search (P : Int → Prop) (bounds : Int × Int) : program (CntOrBrk (Int × Int) Int) :=
  let (lo, hi) := bounds
  choice (bindP (test (lo+1 = hi)) fun _ => «break» lo)
    (bindP (test (lo+1 < hi)) fun _ =>
      let mid := (lo+hi)/2
      choice (bindP (test (P mid)) fun _ => «continue» (mid, hi))
        (bindP (test (¬ P mid)) fun _ => «continue» (lo, mid)))
def binary_search (P : Int → Prop) (lo hi : Int) : program Int :=
  repeat_break (body_binary_search P) (lo, hi)
end SetMonadExamples'

namespace SetProgNotations
scoped notation "CHOOSE" "{" a " | " b "}" => choice a b
scoped notation "CHOOSE" "{" a " | " b " | " c "}" => choice a (choice b c)
scoped notation "CHOOSE" "{" a " | " b " | " c " | " d "}" => choice a (choice b (choice c d))
scoped notation "CHOOSE" "{" a " | " b " | " c " | " d " | " e "}" => choice a (choice b (choice c (choice d e)))
scoped notation "CHOOSE" "{" a " | " b " | " c " | " d " | " e " | " f "}" => choice a (choice b (choice c (choice d (choice e f))))
scoped notation:62 "BREAK " e:63 => SetMonad.«break» e
scoped notation:62 "NEXT " a:63 => SetMonad.«continue» a
scoped notation "CONTINUE" => SetMonad.«continue» ()
scoped syntax:62 "REPEAT " term:65 " FROM " term:0 " DO " term:0 " END" : term
scoped syntax:62 "FOR " ident " FROM " term:0 " TO " term:0 " WITH " term:65 " := " term:0 " DO " term:0 " END" : term
scoped macro_rules
  | `(REPEAT $p:term FROM $a DO $c END) => `(repeat_break (fun $p => $c) $a)
  | `(FOR $i:ident FROM $lo TO $hi WITH $p:term := $a DO $c END) =>
    `(range_iter $lo $hi (fun $i $p => $c) $a)
end SetProgNotations
end MonadLib.SetMonad
