import MonadLib.SetMonad.SetBasic
import MonadLib.StateRelMonad.FixpointLib

namespace MonadLib.SetMonad

open AUXLib FP

local notation "bindP" => SetMonad.bind _ _
local notation "retP" => SetMonad.ret _



-- These order-theoretic results are independent of the choice of monad.
export MonadLib.StateRelMonad (increasing Lfix_fixpoint'
  increasing_mono_increasing mono_intro continuous_intro continuous_const
  mono_cont_pointwise mono_cont_at mono_cont_id mono_cont_const mono_Lfix Lfix_seq_cont_general
  mono_cont_Lfix)

abbrev mono {A : Type u} [Sets.SETS.{u,i,j} A] {B : Type v} [Sets.SETS.{v,k,l} B] (f : A → B) :=
  Proper (Sets.included ==> Sets.included) f

abbrev continuous {A : Type} [Sets.SETS A] {B : Type} [Sets.SETS B] (f : A → B) :=
  StateRelMonad.continuous f

abbrev mono_cont {A : Type} [Sets.SETS A] {B : Type} [Sets.SETS B] (f : A → B) :=
  StateRelMonad.mono_cont f

theorem increasing_program_plus {A B : Type}
    (m n : Nat) (c : Nat -> A -> program B) :
    increasing c -> Sets.included (c n) (c (n + m)) := by
  intro h
  exact sseq_mono_nat_le c h (Nat.le_add_right n m)

theorem increasing_program_le {A B : Type}
    (m n : Nat) (c : Nat -> A -> program B) :
    n <= m -> increasing c -> Sets.included (c n) (c m) := by
  intro hle h
  exact sseq_mono_nat_le c h hle

theorem increasing_program_plus' {B : Type}
    (m n : Nat) (c : Nat -> program B) :
    increasing c -> Sets.included (c n) (c (n + m)) := by
  intro h
  exact sseq_mono_nat_le c h (Nat.le_add_right n m)

theorem increasing_program_le' {B : Type}
    (m n : Nat) (c : Nat -> program B) :
    n <= m -> increasing c -> Sets.included (c n) (c m) := by
  intro hle h
  exact sseq_mono_nat_le c h hle

theorem mono_bind {X C D : Type} [Sets.SETS X]
    (c1 : X -> program D) (c2 : X -> D -> program C) :
    mono c1 -> (forall d, mono fun W => c2 W d) ->
      mono fun W => bindP (c1 W) (c2 W) := by
  intro h1 h2
  constructor
  intro x y hxy c
  rintro ⟨d, hd, hc⟩
  exact ⟨d, h1.proper x y hxy d hd,
    (h2 d).proper x y hxy c hc⟩

theorem mono_bind' {B D : Type}
    (c1 : program B -> program D)
    (c2 : program B -> D -> program B) :
    mono c1 -> (forall d, mono fun W => c2 W d) ->
      mono fun W => bindP (c1 W) (c2 W) :=
  mono_bind c1 c2

theorem mono_choice {X D : Type} [Sets.SETS X]
    (c1 c2 : X -> program D) :
    mono c1 -> mono c2 -> mono fun W => choice (c1 W) (c2 W) := by
  intro h1 h2
  constructor
  intro x y hxy d
  rintro (h | h)
  · exact Or.inl (h1.proper x y hxy d h)
  · exact Or.inr (h2.proper x y hxy d h)

theorem mono_choice' {B D : Type}
    (c1 c2 : program B -> program D) :
    mono c1 -> mono c2 -> mono fun W => choice (c1 W) (c2 W) :=
  mono_choice c1 c2

theorem continuous_const' {B C : Type} (f : program C) :
    continuous fun _ : program B => f :=
  continuous_const f

theorem continuous_bind {X C D : Type}
    [Sets.SETS X] [SETS_Properties X]
    (c1 : X -> program D) (c2 : X -> D -> program C) :
    mono c1 -> continuous c1 ->
    (forall d, mono fun W => c2 W d) ->
    (forall d, continuous fun W => c2 W d) ->
    continuous fun W => bindP (c1 W) (c2 W) := by
  intro hm1 hc1 hm2 hc2 T hT
  have e1 := hc1 T hT
  intro c
  constructor
  · rintro ⟨d, hd, hc⟩
    rcases (e1 d).mp hd with ⟨i, hi⟩
    rcases ((hc2 d T hT) c).mp hc with ⟨j, hj⟩
    let k := max i j
    have hik : i <= k := Nat.le_max_left _ _
    have hjk : j <= k := Nat.le_max_right _ _
    have hTik : Sets.included (T i) (T k) := sseq_mono_nat_le T hT hik
    have hTjk : Sets.included (T j) (T k) := sseq_mono_nat_le T hT hjk
    exact ⟨k, d, hm1.proper _ _ hTik d hi,
      (hm2 d).proper _ _ hTjk c hj⟩
  · rintro ⟨i, d, hd, hc⟩
    exact ⟨d, (e1 d).mpr ⟨i, hd⟩,
      ((hc2 d T hT) c).mpr ⟨i, hc⟩⟩

theorem continuous_bind' {B D : Type}
    (c1 : program B -> program D)
    (c2 : program B -> D -> program B) :
    mono c1 -> continuous c1 ->
    (forall d, mono fun W => c2 W d) ->
    (forall d, continuous fun W => c2 W d) ->
    continuous fun W => bindP (c1 W) (c2 W) :=
  continuous_bind c1 c2

theorem continuous_choice {X D : Type} [Sets.SETS X]
    (c1 c2 : X -> program D) :
    continuous c1 -> continuous c2 ->
      continuous fun W => choice (c1 W) (c2 W) := by
  intro h1 h2 T hT
  have e1 := h1 T hT
  have e2 := h2 T hT
  intro d
  constructor
  · rintro (h | h)
    · rcases (e1 d).mp h with ⟨i, hi⟩
      exact ⟨i, Or.inl hi⟩
    · rcases (e2 d).mp h with ⟨i, hi⟩
      exact ⟨i, Or.inr hi⟩
  · rintro ⟨i, h | h⟩
    · exact Or.inl ((e1 d).mpr ⟨i, h⟩)
    · exact Or.inr ((e2 d).mpr ⟨i, h⟩)

theorem continuous_choice' {B D : Type}
    (c1 c2 : program B -> program D) :
    continuous c1 -> continuous c2 ->
      continuous fun W => choice (c1 W) (c2 W) :=
  continuous_choice c1 c2

theorem mono_cont_intro {A B : Type}
    (f : (A -> program B) -> A -> program B) :
    (forall a, mono_cont fun W => f W a) -> mono_cont f := by
  intro h
  exact mono_cont_pointwise f h

theorem mono_cont_const' {B C : Type} (f : program C) :
    mono_cont fun _ : program B => f :=
  mono_cont_const f

theorem mono_cont_bind {X C D : Type}
    [Sets.SETS X] [SETS_Properties X]
    (c1 : X -> program D) (c2 : X -> D -> program C) :
    mono_cont c1 -> (forall d, mono_cont fun W => c2 W d) ->
      mono_cont fun W => bindP (c1 W) (c2 W) := by
  rintro ⟨hm1, hc1⟩ h2
  exact ⟨mono_bind c1 c2 hm1 (fun d => (h2 d).1),
    continuous_bind c1 c2 hm1 hc1 (fun d => (h2 d).1) (fun d => (h2 d).2)⟩

theorem mono_cont_bind' {B D : Type}
    (c1 : program B -> program D)
    (c2 : program B -> D -> program B) :
    mono_cont c1 -> (forall d, mono_cont fun W => c2 W d) ->
      mono_cont fun W => bindP (c1 W) (c2 W) := by
  rintro ⟨hm1, hc1⟩ h2
  exact ⟨mono_bind' c1 c2 hm1 (fun d => (h2 d).1),
    continuous_bind' c1 c2 hm1 hc1 (fun d => (h2 d).1) (fun d => (h2 d).2)⟩

theorem mono_cont_choice {X D : Type} [Sets.SETS X]
    (c1 c2 : X -> program D) :
    mono_cont c1 -> mono_cont c2 ->
      mono_cont fun W => choice (c1 W) (c2 W) := by
  rintro ⟨hm1, hc1⟩ ⟨hm2, hc2⟩
  exact ⟨mono_choice c1 c2 hm1 hm2, continuous_choice c1 c2 hc1 hc2⟩

theorem mono_cont_choice' {B D : Type}
    (c1 c2 : program B -> program D) :
    mono_cont c1 -> mono_cont c2 ->
      mono_cont fun W => choice (c1 W) (c2 W) := by
  rintro ⟨hm1, hc1⟩ ⟨hm2, hc2⟩
  exact ⟨mono_choice' c1 c2 hm1 hm2, continuous_choice' c1 c2 hc1 hc2⟩

theorem Rec_unfold {X : Type} [Sets.SETS X] [SETS_Properties X]
    (f : X -> X) : mono_cont f -> Sets.equiv (Rec f) (f (Rec f)) := by
  intro h
  unfold Rec
  exact Lfix_fixpoint' f h

theorem Rec_mono {A B : Type} [Sets.SETS A] [Sets.SETS B]
    [SETS_Properties A] [SETS_Properties B] (f : A -> B -> B) :
    (forall a, mono (f a)) ->
    (forall b, mono fun x => f x b) ->
    mono fun x => Rec (f x) := by
  intro hfa hfb
  unfold Rec
  exact mono_Lfix f hfa hfb

theorem Rec_continuous {A B : Type} [Sets.SETS A] [Sets.SETS B]
    [SETS_Properties A] [SETS_Properties B] (f : A -> B -> B) :
    (forall a, mono_cont (f a)) ->
    (forall b, mono_cont fun x => f x b) ->
    continuous fun x => Rec (f x) := by
  intro hfa hfb
  unfold Rec
  exact (mono_cont_Lfix f hfa hfb).2

theorem mono_cont_Rec {A B : Type} [Sets.SETS A] [Sets.SETS B]
    [SETS_Properties A] [SETS_Properties B] (f : A -> B -> B) :
    (forall a, mono_cont (f a)) ->
    (forall b, mono_cont fun x => f x b) ->
    mono_cont fun x => Rec (f x) := by
  intro hfa hfb
  unfold Rec
  exact mono_cont_Lfix f hfa hfb

private theorem Rec_unfold_left {X : Type} [Sets.SETS X] [SETS_Properties X]
    (f : X -> X) (rhs : X) :
    mono_cont f -> Sets.equiv (f (Rec f)) rhs -> Sets.equiv (Rec f) rhs := by
  intro hm h
  exact Sets_equiv_trans (Rec_unfold f hm) h

private theorem Rec_unfold_right {X : Type} [Sets.SETS X] [SETS_Properties X]
    (lhs : X) (f : X -> X) :
    mono_cont f -> Sets.equiv lhs (f (Rec f)) -> Sets.equiv lhs (Rec f) := by
  intro hm h
  exact Sets_equiv_trans h (Sets_equiv_symm (Rec_unfold f hm))

private theorem Rec_unfold_iff_left {X : Type} [Sets.SETS X]
    [SETS_Properties X] (f : X -> X) (rhs : X) :
    mono_cont f ->
      (Sets.equiv (Rec f) rhs <-> Sets.equiv (f (Rec f)) rhs) := by
  intro hm
  constructor
  · intro h
    exact Sets_equiv_trans (Sets_equiv_symm (Rec_unfold f hm)) h
  · intro h
    exact Sets_equiv_trans (Rec_unfold f hm) h

private theorem Rec_unfold_iff_right {X : Type} [Sets.SETS X]
    [SETS_Properties X] (lhs : X) (f : X -> X) :
    mono_cont f ->
      (Sets.equiv lhs (Rec f) <-> Sets.equiv lhs (f (Rec f))) := by
  intro hm
  constructor
  · intro h
    exact Sets_equiv_trans h (Rec_unfold f hm)
  · intro h
    exact Sets_equiv_trans h (Sets_equiv_symm (Rec_unfold f hm))

syntax "set_mono_cont_auto" : tactic
macro_rules
  | `(tactic| set_mono_cont_auto) =>
    `(tactic| first
      | assumption
      | apply mono_cont_id
      | apply mono_cont_const
      | (apply mono_cont_bind <;> (try intro) <;> set_mono_cont_auto)
      | (apply mono_cont_choice <;> set_mono_cont_auto)
      | (apply mono_cont_Rec <;> intro <;> set_mono_cont_auto)
      | (apply mono_cont_Lfix <;> intro <;> set_mono_cont_auto)
      | (change StateRelMonad.mono_cont _; __state_mono_cont_match <;> simp only <;> set_mono_cont_auto)
      | exact mono_cont_at _ _ mono_cont_id
      | (apply mono_cont_pointwise; intro; set_mono_cont_auto))

scoped macro "mono_cont_auto" : tactic => `(tactic| set_mono_cont_auto)
scoped macro "unfold_rec" : tactic =>
  `(tactic| first
    | (apply Rec_unfold_left; · set_mono_cont_auto)
    | (apply Rec_unfold_right; · set_mono_cont_auto))
scoped macro "unfold_rec" " in " h:Lean.Parser.Tactic.locationHyp : tactic =>
  `(tactic| first
    | rw [Rec_unfold_iff_left _ _ (by set_mono_cont_auto)] at $h
    | rw [Rec_unfold_iff_right _ _ (by set_mono_cont_auto)] at $h)
scoped macro "unfold_rec_in " h:Lean.Parser.Tactic.locationHyp : tactic => `(tactic| unfold_rec in $h)

theorem repeat_break_unfold {A B : Type} (body : A → program (CntOrBrk A B)) :
    Sets.equiv (repeat_break body) (repeat_break_f body (repeat_break body)) := by
  apply Rec_unfold
  unfold repeat_break_f
  apply mono_cont_pointwise
  intro a
  apply mono_cont_bind _ _ (mono_cont_const _)
  intro x
  cases x with
  | by_continue a => exact mono_cont_at _ a mono_cont_id
  | by_break b => exact mono_cont_const _

theorem range_iter_unfold_aux {A : Type} (hi : Nat) (body : Nat → A → program A) :
    Sets.equiv (fun p : Nat × A => range_iter p.1 hi body p.2)
      (range_iter_f hi body fun p => range_iter p.1 hi body p.2) := by
  apply Rec_unfold
  apply mono_cont_pointwise
  rintro ⟨i, a⟩
  unfold range_iter_f
  apply mono_cont_choice _ _ _ (mono_cont_const _)
  apply mono_cont_bind _ _ (mono_cont_const _)
  intro _
  apply mono_cont_bind _ _ (mono_cont_const _)
  intro b
  exact mono_cont_at _ (i+1,b) mono_cont_id

theorem range_iter_unfold {A : Type} (lo hi : Nat) (body : Nat → A → program A) :
    Sets.equiv (range_iter lo hi body) (fun a =>
      range_iter_f hi body (fun p => range_iter p.1 hi body p.2) (lo,a)) :=
  fun a => range_iter_unfold_aux hi body (lo,a)

theorem range_iter_break_unfold_aux {A B : Type} (hi : Nat) (body : Nat → A → program (CntOrBrk A B)) :
    Sets.equiv (fun p : Nat × A => range_iter_break p.1 hi body p.2)
      (range_iter_break_f hi body fun p => range_iter_break p.1 hi body p.2) := by
  apply Rec_unfold
  apply mono_cont_pointwise
  rintro ⟨i, a⟩
  unfold range_iter_break_f
  apply mono_cont_choice _ _ _ (mono_cont_const _)
  apply mono_cont_bind _ _ (mono_cont_const _)
  intro _
  apply mono_cont_bind _ _ (mono_cont_const _)
  intro x
  cases x with
  | by_continue b => exact mono_cont_at _ (i+1,b) mono_cont_id
  | by_break b => exact mono_cont_const _

theorem range_iter_break_unfold {A B : Type} (lo hi : Nat) (body : Nat → A → program (CntOrBrk A B)) :
    Sets.equiv (range_iter_break lo hi body) (fun a =>
      range_iter_break_f hi body (fun p => range_iter_break p.1 hi body p.2) (lo,a)) :=
  fun a => range_iter_break_unfold_aux hi body (lo,a)

end MonadLib.SetMonad
