import MonadLib.Monad

namespace MonadLib.OptionMonad

instance option_monad : MonadLib.Monad Option where
  bind := Option.bind
  ret := some

def option_map (A : Type u) (B : Type v) (f : A → B) (x : Option A) : Option B :=
  match x with
  | none => none
  | some a => some (f a)

instance option_fmap : FMap Option where
  fmap := option_map _ _

theorem fmap_Some {A B : Type u} (f : A → B) (mx : Option A) (y : B) :
    MonadLib.fmap f mx = some y ↔ ∃ x, mx = some x ∧ y = f x := by
  cases mx with
  | none => simp [MonadLib.fmap, option_fmap, option_map]
  | some a => simp [MonadLib.fmap, option_fmap, option_map, eq_comm]

theorem fmap_Some_1 {A B : Type u} (f : A → B) (mx : Option A) (y : B) :
    MonadLib.fmap f mx = some y → ∃ x, mx = some x ∧ y = f x := (fmap_Some f mx y).mp
theorem fmap_Some_2 {A B : Type u} (f : A → B) (mx : Option A) (x : A) :
    mx = some x → MonadLib.fmap f mx = some (f x) := fun h => h ▸ rfl
theorem fmap_None {A B : Type u} (f : A → B) (mx : Option A) :
    MonadLib.fmap f mx = none ↔ mx = none := by
  cases mx <;> simp [MonadLib.fmap, option_fmap, option_map]
theorem option_fmap_id {A : Type u} (mx : Option A) : MonadLib.fmap id mx = mx := by cases mx <;> rfl

theorem bind_Some {A B : Type u} (f : A → Option B) (mx : Option A) (y : B) :
    MonadLib.bind mx f = some y ↔ ∃ x, mx = some x ∧ f x = some y := by
  cases mx <;> simp [MonadLib.bind, option_monad, Option.bind]
theorem bind_None {A B : Type u} (f : A → Option B) (mx : Option A) :
    MonadLib.bind mx f = none ↔ mx = none ∨ ∃ x, mx = some x ∧ f x = none := by
  cases mx <;> simp [MonadLib.bind, option_monad, Option.bind]
theorem bind_with_Some {A : Type u} (mx : Option A) : MonadLib.bind mx some = mx := by cases mx <;> rfl
theorem bind_Some_l {A B : Type u} (f : A → Option B) (x : A) : MonadLib.bind (some x) f = f x := rfl
theorem bind_None_l {A B : Type u} (f : A → Option B) : MonadLib.bind none f = none := rfl

macro "simpl_option" : tactic =>
  `(tactic| repeat first | rewrite [bind_Some_l] at * | rewrite [bind_None_l] at *)
macro "simpl_option" "/=" : tactic => `(tactic| (simpl_option; try dsimp at *))

namespace OptionProgNotations
scoped notation "MAP " e " FOR " x " IN " mx => MonadLib.fmap (fun x => e) mx
end OptionProgNotations

end MonadLib.OptionMonad
