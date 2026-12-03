import MonadLib.SetMonad.SetMonad
import MonadLib.ListMonad.ListMonad
import MonadLib.OptionMonad.OptionMonad

open scoped MonadLib.MonadNotation

namespace MonadNotationMigrationTests
namespace List
open scoped MonadLib.ListMonad.ListProgNotations

def pick_small : List Int := CHOOSE { MonadLib.ret 0 | MonadLib.ret 1 | MonadLib.ret 2 }
example : pick_small = [0,1,2] := rfl
example (a b c d e f : List Nat) :
    CHOOSE { a | b | c | d | e | f } = a ++ (b ++ (c ++ (d ++ (e ++ f)))) := rfl
def doubles (xs : List Int) : List Int := MAP x + x FOR x IN xs
example : doubles [1,2,3] = [2,4,6] := rfl
example (xs : List Int) : doubles xs = MonadLib.fmap (fun x => x+x) xs := rfl
def pairs (xs ys : List Int) : List (Int × Int) :=
  x <- xs ;; y <- ys ;; MonadLib.ret (x,y)
example : pairs [1,2] [3,4] = [(1,3),(1,4),(2,3),(2,4)] := rfl
example {A B : Type u} (a : A) (xs : List A) (f : A → List B) :
    MonadLib.bind (a :: xs) f = f a ++ MonadLib.bind xs f := rfl
example {A B : Type u} (a : A) (xs : List A) (f : A → Option B) (bad : f a = none) :
    MonadLib.ListMonad.mapM f (a :: xs) = none :=
  (MonadLib.ListMonad.mapM_None _ _).mpr (.Exists_cons_hd _ _ bad)
end List

namespace Option
open scoped MonadLib.OptionMonad.OptionProgNotations
def add_opt (mx my : Option Int) : Option Int :=
  x <- mx ;; y <- my ;; MonadLib.ret (x+y)
example : add_opt (some 2) (some 3) = some 5 := rfl
example : add_opt none (some 3) = none := rfl
example : add_opt (some 2) none = none := rfl
def incr_opt (mx : Option Int) : Option Int := MAP x+1 FOR x IN mx
example : incr_opt (some 4) = some 5 := rfl
example : incr_opt none = none := rfl
example (mx : Option Int) : incr_opt mx = MonadLib.fmap (fun x => x+1) mx := rfl
example {A B : Type u} (f : A → Option B) (x : A) :
    MonadLib.bind (some x) f = f x ∧ MonadLib.bind none f = none := by
  simpl_option
  exact ⟨rfl,rfl⟩
end Option

namespace Sets
open MonadLib.SetMonad
open scoped MonadLib.SetMonad MonadLib.SetMonad.SetProgNotations

def pick_bit : program Nat := CHOOSE { MonadLib.ret 0 | MonadLib.ret 1 }
example : pick_bit = choice (MonadLib.ret 0) (MonadLib.ret 1) := rfl
example : (CHOOSE { MonadLib.ret 0 | MonadLib.ret 1 | MonadLib.ret 2 } : program Nat) = choice (MonadLib.ret 0) (choice (MonadLib.ret 1) (MonadLib.ret 2)) := rfl
def sum_upto (n : Nat) : program Nat :=
  REPEAT (k,acc) FROM (0,0) DO
    CHOOSE { assume (k ≤ n) ;; NEXT (k+1,acc+k) | assume (k > n) ;; BREAK acc }
  END
example (n : Nat) : sum_upto n = repeat_break (fun (k,acc) =>
    choice (MonadLib.SetMonad.bind _ _ (test (k ≤ n)) fun _ => «continue» (k+1,acc+k))
      (MonadLib.SetMonad.bind _ _ (test (k > n)) fun _ => «break» acc)) (0,0) := rfl
def sum_for (n : Nat) : program Nat :=
  FOR i FROM 0 TO n WITH acc := 0 DO MonadLib.ret (acc+i) END
example (n : Nat) : sum_for n = range_iter 0 n (fun i acc => MonadLib.ret (acc+i)) 0 := rfl

def rec_body (W : Nat → program Nat) (n : Nat) : program Nat := choice (MonadLib.ret n) (W n)
example : mono_cont rec_body := by unfold rec_body; mono_cont_auto
example : mono_cont (fun W : Nat → program Nat => W) := by mono_cont_auto
example : mono_cont (fun _ : Nat → program Nat => (MonadLib.ret 0 : program Nat)) := by mono_cont_auto
example : mono_cont (fun W : Nat → program Nat => W 0) := by mono_cont_auto
example : mono_cont (fun W : Nat → program Nat => MonadLib.SetMonad.bind _ _ (W 0) (fun x => W x)) := by mono_cont_auto
example : mono_cont (fun W : Nat → program Nat => choice (W 0) (W 1)) := by mono_cont_auto
example (b : Bool) : mono_cont (fun W : Nat → program Nat => match b with
    | true => W 0 | false => MonadLib.ret 0) := by mono_cont_auto
example : mono_cont (fun W : Nat → program Nat => match true with
    | true => W 0 | false => MonadLib.ret 0) := by mono_cont_auto
example : mono_cont (fun W : Nat → program Nat => Rec (fun R n => choice (W n) (R n))) := by
  mono_cont_auto
example : _root_.Sets.equiv (Rec rec_body) (rec_body (Rec rec_body)) := by
  unfold_rec
  exact Sets_equiv_refl _
example (X : Nat → program Nat) (h : _root_.Sets.equiv (Rec rec_body) X) :
    _root_.Sets.equiv (rec_body (Rec rec_body)) X := by unfold_rec in h; exact h
def hoare_body (_ : Nat → program Nat) (n : Nat) : program Nat := MonadLib.ret n
example (n : Nat) : Hoare (Rec hoare_body n) (fun r => r = n) := by
  hoare_rec (fun _ => True) (fun n r => r = n)
  · intro W ih a _; exact Hoare_ret _ _ rfl
  · trivial
example (P : Prop) : Hoare (MonadLib.SetMonad.bind _ _ (test P) (fun _ => choice (MonadLib.ret 1) (MonadLib.ret 1))) (fun n : Nat => n = 1) := by
  hoare_auto

example {A : Type u} {B : Type v} (a : A) (f : A → program B) :
    _root_.Sets.equiv (MonadLib.SetMonad.bind A B (MonadLib.SetMonad.ret A a) f) (f a) :=
  bind_ret_l A B a f
example (p : program Nat) (Q : Nat → Prop) (h : Hoare p Q) :
    Hoare (MonadLib.SetMonad.bind Nat Nat p (MonadLib.SetMonad.ret Nat)) Q := by
  hoare_apply h
example (P Q R : Nat → Prop) (p : program Nat) (h₁ : Hoare p P) (h₂ : Hoare p Q) (h₃ : Hoare p R) :
    Hoare p (fun n => P n ∧ Q n ∧ R n) := by
  hoare_conj <;> assumption
example (p : program Nat) (q : Nat → program Nat) (P Q : Nat → Prop)
    (hp : Hoare p P) (hq : ∀ a, P a → Hoare (q a) Q) :
    Hoare (MonadLib.SetMonad.bind Nat Nat p q) Q := by
  hoare_bind hp
  apply hq <;> assumption
example (p : program Nat) (c : Nat → program Nat) :
    _root_.Sets.equiv (MonadLib.SetMonad.bind Nat Nat (MonadLib.SetMonad.bind Nat Nat p c) (MonadLib.SetMonad.ret Nat))
      (MonadLib.SetMonad.bind Nat Nat p c) := by
  monad_law <;> exact Sets_equiv_refl _
example (p q : program Nat) (f g : Nat → program Nat) (hp : _root_.Sets.equiv p q)
    (hg : ∀ n, _root_.Sets.equiv (f n) (g n)) :
    _root_.Sets.equiv (MonadLib.SetMonad.bind Nat Nat p f) (MonadLib.SetMonad.bind Nat Nat q g) := by
  monad_equiv
example (p : program Nat) (Q : Nat → Prop) (h : Hoare p Q) : Hoare p Q := by hoare_apply h

example (p : program Nat) (q : Nat → program Nat) (P Q : Nat → Prop) (R : Prop)
    (h : R → Hoare p P) (hr : R) (k : ∀ a, P a → Hoare (q a) Q) :
    Hoare (MonadLib.SetMonad.bind Nat Nat p q) Q := by
  hoare_bind h
  · exact hr
  · apply k <;> assumption
example (p : program Nat) (q : Nat → program Nat) (P Q : Nat → Prop)
    (k : ∀ a, P a → Hoare (q a) Q) (hp : Hoare p P) :
    let b := MonadLib.SetMonad.bind Nat Nat p q; Hoare b Q := by
  intro b
  hoare_bind hp
  apply k <;> assumption
example (p : program Nat) (Q : Nat → Prop) (h : Hoare p Q) : Hoare p Q := by
  fail_if_success hoare_auto
  exact h
example (p p' : program Nat) (q : Nat → program Nat) (Q : Nat → Prop)
    (h : Nonempty (∀ c : program Nat, Hoare c Q)) : Hoare (MonadLib.SetMonad.bind Nat Nat (choice p p') q) Q := by
  hoare_step
  · guard_target =ₛ Hoare (MonadLib.SetMonad.bind Nat Nat p q) Q
    exact (Classical.choice h) _
  · guard_target =ₛ Hoare (MonadLib.SetMonad.bind Nat Nat p' q) Q
    exact (Classical.choice h) _

example (p p' : program Nat) (q : Nat → program Nat) (Q : Nat → Prop)
    (h : ∀ c : program Nat, Hoare c Q) : Hoare (MonadLib.SetMonad.bind Nat Nat (choice p p') q) Q := by
  hoare_step
example (p : program Nat) (Q : Nat → Prop) (R : Prop) (h : R → Hoare p Q) (hr : R) :
    Hoare p Q := by hoare_apply h
example (b : Bool) : Hoare (match b with
    | true => MonadLib.SetMonad.ret Bool true
    | false => MonadLib.SetMonad.ret Bool false) (fun x => x = b) := by
  hoare_step

example (b : Bool) (p q : program Nat) (Q : Nat → Prop) (h : Hoare p Q) (k : Hoare q Q) :
    Hoare (match b with | true => p | false => q) Q := by
  fail_if_success hoare_step
  hoare_auto
example (b : Bool) (p : program Nat) (h : ∀ Q, Hoare p Q) :
    Hoare p (fun x => match b with | true => x = 0 | false => x = 1) := by
  fail_if_success hoare_step
  fail_if_success hoare_auto
  exact h _
#print axioms Hoare_range_iter_break
#print axioms range_iter_break_unfold
end Sets
end MonadNotationMigrationTests
