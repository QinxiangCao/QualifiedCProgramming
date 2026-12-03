import MonadLib.OptionMonad.OptionMonad
import AUXLib.ListLib.Base

namespace MonadLib.ListMonad

instance list_monad : MonadLib.Monad List where
  bind xs f := xs.flatMap f
  ret x := [x]

instance list_fmap : FMap List where
  fmap := List.map

def mapM {M : Type u → Type v} [MonadLib.Monad M] {A B : Type u} (f : A → M B) : List A → M (List B)
  | [] => MonadLib.ret []
  | x :: xs => MonadLib.bind (f x) fun y =>
      MonadLib.bind (mapM f xs) fun ys => MonadLib.ret (y :: ys)

-- Coq.Lists.List.Exists, used by the failure contract of mapM.
inductive ListExists {A : Type u} (P : A → Prop) : List A → Prop where
  | Exists_cons_hd (x : A) (xs : List A) : P x → ListExists P (x :: xs)
  | Exists_cons_tl (x : A) (xs : List A) : ListExists P xs → ListExists P (x :: xs)

section
variable {A B : Type u} (f : A → Option B)

theorem mapM_ext (g : A → Option B) (xs : List A) (h : ∀ x, f x = g x) :
    mapM f xs = mapM g xs := by rw [funext h]

theorem Forall2_mapM_ext (g : A → Option B) (xs ys : List A)
    (h : AUXLib.Forall2 (fun x y => f x = g y) xs ys) : mapM f xs = mapM g ys := by
  induction h with
  | nil => rfl
  | cons he _ ih => simp only [mapM, he, ih]

theorem Forall_mapM_ext (g : A → Option B) (xs : List A) (h : AUXLib.Forall (fun x => f x = g x) xs) :
    mapM f xs = mapM g xs := by
  induction h with
  | nil => rfl
  | cons he _ ih => simp only [mapM, he, ih]

theorem mapM_Some_1 (xs : List A) (ys : List B) (h : mapM f xs = some ys) :
    AUXLib.Forall2 (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    rw [mapM] at h
    obtain ⟨y, hy, hr⟩ := (OptionMonad.bind_Some _ _ _).mp h
    obtain ⟨zs, hz, hend⟩ := (OptionMonad.bind_Some _ _ _).mp hr
    change some (y :: zs) = some ys at hend
    cases hend
    exact .cons hy (ih zs hz)

theorem mapM_Some_2 (xs : List A) (ys : List B) (h : AUXLib.Forall2 (fun x y => f x = some y) xs ys) :
    mapM f xs = some ys := by
  induction h with
  | nil => rfl
  | cons he _ ih => simp only [mapM, he, ih, OptionMonad.bind_Some_l]; rfl

theorem mapM_Some (xs : List A) (ys : List B) :
    mapM f xs = some ys ↔ AUXLib.Forall2 (fun x y => f x = some y) xs ys :=
  ⟨mapM_Some_1 f xs ys, mapM_Some_2 f xs ys⟩

theorem mapM_None_1 (xs : List A) (h : mapM f xs = none) : ListExists (fun x => f x = none) xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases he : f x with
    | none => exact .Exists_cons_hd x xs he
    | some y =>
      cases ht : mapM f xs with
      | none => exact .Exists_cons_tl x xs (ih ht)
      | some ys => simp [mapM, he, ht, MonadLib.bind, MonadLib.ret, OptionMonad.option_monad, Option.bind] at h

theorem mapM_None_2 (xs : List A) (h : ListExists (fun x => f x = none) xs) : mapM f xs = none := by
  induction h with
  | Exists_cons_hd x xs he => rw [mapM, he]; rfl
  | Exists_cons_tl x xs _ ih =>
    cases he : f x <;> simp [mapM, he, ih, MonadLib.bind, OptionMonad.option_monad, Option.bind]

theorem mapM_None (xs : List A) : mapM f xs = none ↔ ListExists (fun x => f x = none) xs :=
  ⟨mapM_None_1 f xs, mapM_None_2 f xs⟩

theorem mapM_app (xs ys : List A) :
    mapM f (xs ++ ys) = MonadLib.bind (mapM f xs) fun bs =>
      MonadLib.bind (mapM f ys) fun cs => MonadLib.ret (bs ++ cs) := by
  induction xs with
  | nil => cases he : mapM f ys <;> simp [mapM, he, MonadLib.bind, MonadLib.ret, OptionMonad.option_monad, Option.bind]
  | cons x xs ih =>
    cases he : f x <;> cases ht : mapM f xs <;> cases hr : mapM f ys <;>
      simp [mapM, he, ht, hr, ih, MonadLib.bind, MonadLib.ret, OptionMonad.option_monad, Option.bind]

end

namespace ListProgNotations
scoped notation "CHOOSE" "{" a " | " b "}" => a ++ b
scoped notation "CHOOSE" "{" a " | " b " | " c "}" => a ++ (b ++ c)
scoped notation "CHOOSE" "{" a " | " b " | " c " | " d "}" => a ++ (b ++ (c ++ d))
scoped notation "CHOOSE" "{" a " | " b " | " c " | " d " | " e "}" => a ++ (b ++ (c ++ (d ++ e)))
scoped notation "CHOOSE" "{" a " | " b " | " c " | " d " | " e " | " f "}" => a ++ (b ++ (c ++ (d ++ (e ++ f))))
scoped notation "MAP " e " FOR " x " IN " xs => MonadLib.fmap (fun x => e) xs
end ListProgNotations

end MonadLib.ListMonad
