import MonadLib.UnifiedTactics
import MonadLib.MonadErr.monadesafe_lib
import AUXLib.ListLib

/-
Lean counterpart of Rocq/MonadLib/Examples/union_find_err.v and
Rocq/examples/QCP_demos_LLM/union_find_err_rel_lib.v.
The state model retains the parent/rank invariant and finite class-size bound.
The case's Rocq Equiv instance is equality; its Lean annotation explicitly maps
`equiv` to `Eq`. Model correctness below is proved independently of generated auto.
-/

namespace SimpleC.EE.QCP_demos_LLM.union_find_err_rel_lib
open AUXLib MonadLib
open scoped MonadNotation

abbrev elem := Int

structure uf_state where
  uf_size : Int
  uf_parent : elem → elem
  uf_rank : elem → Int

def valid (s : uf_state) (x : elem) : Prop := 0 <= x ∧ x < s.uf_size
def same_class (repr_of : elem → elem) (x y : elem) : Prop := repr_of x = repr_of y
def parent_closed (s : uf_state) : Prop := ∀ x, valid s x → valid s (s.uf_parent x)
def rank_nonnegative (s : uf_state) : Prop := ∀ x, valid s x → 0 <= s.uf_rank x
def rank_increases_along_parent (s : uf_state) : Prop :=
  ∀ x, valid s x → s.uf_parent x ≠ x → s.uf_rank x < s.uf_rank (s.uf_parent x)
def uf_inv (s : uf_state) : Prop :=
  parent_closed s ∧ rank_nonnegative s ∧ rank_increases_along_parent s

inductive parent_chain (s : uf_state) : elem → elem → Prop where
  | refl (x) : valid s x → parent_chain s x x
  | step (x y z) : valid s x → s.uf_parent x = y → parent_chain s y z → parent_chain s x z

def root_of (s : uf_state) (x r : elem) : Prop :=
  valid s x ∧ parent_chain s x r ∧ valid s r ∧ s.uf_parent r = r
def legal (s : uf_state) (repr_of : elem → elem) : Prop :=
  ∀ x, valid s x → valid s (repr_of x) ∧ repr_of (repr_of x) = repr_of x
def enum_elems (n : Int) : List Int := (List.range n.toNat).map Int.ofNat
def count_if : List Int → (Int → Bool) → Int
  | [], _ => 0
  | x :: xs, p => (if p x then 1 else 0) + count_if xs p
def class_test (repr_of : elem → elem) (r z : elem) : Bool := decide (repr_of z = r)
def class_size (s : uf_state) (repr_of : elem → elem) (r : elem) : Int :=
  count_if (enum_elems s.uf_size) (class_test repr_of r)
def root_rank_lt_class_size (s : uf_state) (repr_of : elem → elem) : Prop :=
  ∀ r, valid s r → repr_of r = r → s.uf_rank r < class_size s repr_of r
def uf_models (s : uf_state) (repr_of : elem → elem) : Prop :=
  ∀ x, valid s x → root_of s x (repr_of x)
def uf_abstract (s : uf_state) (repr_of : elem → elem) : Prop :=
  legal s repr_of ∧ uf_inv s ∧ uf_models s repr_of ∧ root_rank_lt_class_size s repr_of
def merge (D : elem → Prop) (repr_of : elem → elem) (x y : elem)
    (repr_of' : elem → elem) : Prop :=
  ∀ a b, D a → D b → (same_class repr_of' a b ↔ same_class repr_of a b ∨
    (same_class repr_of a x ∧ same_class repr_of b y) ∨
    (same_class repr_of a y ∧ same_class repr_of b x))

def set_parent_state (x p : elem) (s : uf_state) : uf_state :=
  { s with uf_parent := fun z => if z = x then p else s.uf_parent z }
def set_rank_state (x k : elem) (s : uf_state) : uf_state :=
  { s with uf_rank := fun z => if z = x then k else s.uf_rank z }
def inc_rank_state (x : elem) (s : uf_state) : uf_state := set_rank_state x (s.uf_rank x+1) s
def parent_write_safe (s : uf_state) (x p : elem) : Prop := valid s x ∧ valid s p
def rank_bump_safe (s : uf_state) (x : elem) : Prop :=
  valid s x ∧ 0 <= s.uf_rank x ∧ s.uf_rank x+1 <= s.uf_size

def read_parent (x : elem) : program uf_state elem :=
  p <- (assertS (fun s => valid s x) ;; get' (fun s => s.uf_parent x)) ;;
  assertS (fun s => valid s p) ;; MonadErr.ret p
def read_rank (x : elem) : program uf_state Int :=
  assertS (fun s => valid s x) ;; get' (fun s => s.uf_rank x)
def write_parent (x p : elem) : program uf_state Unit :=
  assertS (fun s => parent_write_safe s x p) ;; update' (set_parent_state x p)
def bump_rank (x : elem) : program uf_state Unit :=
  assertS (fun s => rank_bump_safe s x) ;; update' (inc_rank_state x)
def uf_find_f (W : elem → program uf_state elem) : elem → program uf_state elem := fun x =>
  p <- read_parent x ;;
  choice (testPure (p = x) ;; MonadErr.ret x)
    (testPure (p ≠ x) ;; y <- W p ;; write_parent x y ;; MonadErr.ret y)
noncomputable def uf_find : elem → program uf_state elem := FP.BW_fix uf_find_f
noncomputable def uf_union (x y : elem) : program uf_state Unit :=
  rx <- uf_find x ;; ry <- uf_find y ;;
  choice (testPure (rx = ry) ;; MonadErr.ret ())
    (testPure (rx ≠ ry) ;; rx_rank <- read_rank rx ;; ry_rank <- read_rank ry ;;
      choice (testPure (ry_rank < rx_rank) ;; write_parent ry rx)
        (choice (testPure (rx_rank < ry_rank) ;; write_parent rx ry)
          (testPure (rx_rank = ry_rank) ;; write_parent rx ry ;; bump_rank ry)))

def uf_find_spec (x : elem) : Prop := ∀ repr_of,
  Hoare (fun s => uf_abstract s repr_of ∧ valid s x) (uf_find x)
    (fun y s => y = repr_of x ∧ uf_abstract s repr_of)
def uf_union_spec (x y : elem) : Prop := ∀ repr_of,
  Hoare (fun s => uf_abstract s repr_of ∧ valid s x ∧ valid s y) (uf_union x y)
    (fun _ s => ∃ repr_of', uf_abstract s repr_of' ∧ merge (valid s) repr_of x y repr_of')

def applyf {A B : Type} (f : A → B) (a : A) : B := f a
def uf_state_of (n : Int) (parents ranks : List Int) : uf_state where
  uf_size := n
  uf_parent x := if 0 <= x then if x < n then Znth x parents 0 else 0 else 0
  uf_rank x := if 0 <= x then if x < n then Znth x ranks 0 else 0 else 0

noncomputable def uf_find_after_read (x p : elem) : program uf_state elem :=
  choice (testPure (p = x) ;; MonadErr.ret x)
    (testPure (p ≠ x) ;; y <- uf_find p ;; write_parent x y ;; MonadErr.ret y)
def uf_find_after_rec (x y : elem) : program uf_state elem := write_parent x y ;; MonadErr.ret y
def uf_union_after_find_y (rx ry : elem) : program uf_state Unit :=
  choice (testPure (rx = ry) ;; MonadErr.ret ())
    (testPure (rx ≠ ry) ;; rx_rank <- read_rank rx ;; ry_rank <- read_rank ry ;;
      choice (testPure (ry_rank < rx_rank) ;; write_parent ry rx)
        (choice (testPure (rx_rank < ry_rank) ;; write_parent rx ry)
          (testPure (rx_rank = ry_rank) ;; write_parent rx ry ;; bump_rank ry)))
noncomputable def uf_union_after_find_x (y rx : elem) : program uf_state Unit :=
  ry <- uf_find y ;; uf_union_after_find_y rx ry
def uf_union_after_rank_rx (rx ry rx_rank : elem) : program uf_state Unit :=
  ry_rank <- read_rank ry ;;
  choice (testPure (ry_rank < rx_rank) ;; write_parent ry rx)
    (choice (testPure (rx_rank < ry_rank) ;; write_parent rx ry)
      (testPure (rx_rank = ry_rank) ;; write_parent rx ry ;; bump_rank ry))
def uf_union_after_rank_ry (rx ry rx_rank ry_rank : elem) : program uf_state Unit :=
  choice (testPure (ry_rank < rx_rank) ;; write_parent ry rx)
    (choice (testPure (rx_rank < ry_rank) ;; write_parent rx ry)
      (testPure (rx_rank = ry_rank) ;; write_parent rx ry ;; bump_rank ry))

theorem uf_state_of_parent_read (n : Int) (ps rs : List Int) (x : Int) (h : 0 <= x ∧ x < n) :
    (uf_state_of n ps rs).uf_parent x = Znth x ps 0 := by
  simp only [uf_state_of, if_pos h.1, if_pos h.2]
theorem uf_state_of_rank_read (n : Int) (ps rs : List Int) (x : Int) (h : 0 <= x ∧ x < n) :
    (uf_state_of n ps rs).uf_rank x = Znth x rs 0 := by
  simp only [uf_state_of, if_pos h.1, if_pos h.2]
theorem uf_state_of_valid (n : Int) (ps rs : List Int) (x : Int) :
    valid (uf_state_of n ps rs) x ↔ 0 <= x ∧ x < n := Iff.rfl

private theorem clamped_update (n : Int) (l : List Int) (x v : Int)
    (hx : 0 <= x ∧ x < n) (hlen : Zlength l = n) :
    (fun z => if z = x then v else if 0 <= z then if z < n then Znth z l 0 else 0 else 0) =
    (fun z => if 0 <= z then if z < n then Znth z (replace_Znth x v l) 0 else 0 else 0) := by
  funext z
  by_cases hz : z = x
  · subst z
    simp only [if_pos rfl, if_pos hx.1, if_pos hx.2]
    exact (Znth_replace_Znth_Same 0 l x v (by omega)).symm
  · simp only [if_neg hz]
    by_cases hz0 : 0 <= z
    · simp only [if_pos hz0]
      by_cases hzn : z < n
      · simp only [if_pos hzn]
        exact (Znth_replace_Znth_Diff 0 l x z v (by omega) (by omega) (by omega)).symm
      · simp only [if_neg hzn]
    · simp only [if_neg hz0]

theorem uf_state_of_set_parent_replace (n : Int) (ps rs : List Int) (x p : Int)
    (hx : 0 <= x ∧ x < n) (hlen : Zlength ps = n) :
    set_parent_state x p (uf_state_of n ps rs) = uf_state_of n (replace_Znth x p ps) rs := by
  unfold set_parent_state uf_state_of
  congr 1
  exact clamped_update n ps x p hx hlen

theorem uf_state_of_set_rank_replace (n : Int) (ps rs : List Int) (x k : Int)
    (hx : 0 <= x ∧ x < n) (hlen : Zlength rs = n) :
    set_rank_state x k (uf_state_of n ps rs) = uf_state_of n ps (replace_Znth x k rs) := by
  unfold set_rank_state uf_state_of
  congr 1
  exact clamped_update n rs x k hx hlen

theorem uf_state_of_inc_rank_replace (n : Int) (ps rs : List Int) (x : Int)
    (hx : 0 <= x ∧ x < n) (hlen : Zlength rs = n) :
    inc_rank_state x (uf_state_of n ps rs) = uf_state_of n ps (replace_Znth x (Znth x rs 0+1) rs) := by
  unfold inc_rank_state
  rw [uf_state_of_rank_read n ps rs x hx]
  exact uf_state_of_set_rank_replace n ps rs x _ hx hlen

theorem uf_find_unfold : FP.equiv uf_find (uf_find_f uf_find) := by
  unfold uf_find
  apply MonadLib.BW_fixpoint'
  unfold uf_find_f
  err_mono_cont_auto

theorem uf_hoare_safe__abstract_specs {A : Type} (P : uf_state → Prop)
    (c : program uf_state A) (Q : A → uf_state → Prop) (s : uf_state)
    (h : Hoare P c Q) (hp : P s) : safeExec (Eq s) c Q := by
  exact ⟨s, rfl, (wp_Hoare_iff P Q c).mpr h s hp⟩

theorem uf_return_post__abstract_specs {A : Type} (a : A) (s : uf_state)
    (Q : A → uf_state → Prop) (h : safeExec (Eq s) (MonadErr.ret a) Q) : Q a s := by
  rcases h with ⟨s', he, hs⟩
  subst s'
  exact (wp_ret a Q s).mp hs

theorem bump_rank_bound__union_updates (n : Int) (ps rs : List Int) (x : Int)
    (X : Unit → uf_state → Prop) (hx : 0 <= x ∧ x < n)
    (h : safeExec (Eq (uf_state_of n ps rs)) (bump_rank x) X) :
    Znth x rs 0 + 1 <= n := by
  rcases h with ⟨s, he, hs⟩
  subst s
  have ha := ((wp_bind _ _ _ _).mp hs)
  have hb := ((wp_assertS _ _ _).mp ha).1
  change valid (uf_state_of n ps rs) x ∧
    0 <= (uf_state_of n ps rs).uf_rank x ∧
    (uf_state_of n ps rs).uf_rank x + 1 <= n at hb
  rw [uf_state_of_rank_read n ps rs x hx] at hb
  exact hb.2.2

theorem find_write_safe__find_steps (s : uf_state) (x r : elem)
    (X : elem → uf_state → Prop) (h : safeExec (Eq s) (uf_find_after_rec x r) X) :
    safeExec (Eq (set_parent_state x r s)) (MonadErr.ret r) X := by
  rcases h with ⟨s', he, hs⟩
  subst s'
  have h1 := (wp_bind _ _ _ _).mp hs
  have h2 := (wp_bind _ _ _ _).mp h1
  have h3 := ((wp_assertS _ _ _).mp h2).2
  have h4 := (wp_update' _ _ _).mp h3
  exact ⟨set_parent_state x r s, rfl, h4 _ rfl⟩

theorem find_read_safe__find_steps (s : uf_state) (x : elem)
    (X : elem → uf_state → Prop) (h : safeExec (Eq s) (uf_find x) X) :
    safeExec (Eq s) (uf_find_after_read x (s.uf_parent x)) X := by
  rcases h with ⟨s', he, hs⟩
  subst s'
  have hb := (wp_progequiv _ _ X (uf_find_unfold x) s).mpr hs
  have h1 := (wp_bind _ _ _ _).mp hb
  have h2 := (wp_bind _ _ _ _).mp h1
  have h3 := (wp_bind _ _ _ _).mp h2
  have h4 := ((wp_assertS _ _ _).mp h3).2
  have h5 := (wp_get' _ _ _).mp h4 (s.uf_parent x) rfl
  have h6 := (wp_bind _ _ _ _).mp h5
  have h7 := ((wp_assertS _ _ _).mp h6).2
  have h8 := (wp_ret _ _ _).mp h7
  exact ⟨s, rfl, h8⟩

theorem find_bind_valid__find_steps {A : Type} (s : uf_state) (p : elem)
    (k : elem → program uf_state A) (X : A → uf_state → Prop)
    (h : safeExec (Eq s) (MonadErr.bind (uf_find p) k) X) : valid s p := by
  rcases h with ⟨s', he, hs⟩
  subst s'
  have h0 := (wp_bind _ _ _ _).mp hs
  have hb := (wp_progequiv _ _ _ (uf_find_unfold p) s).mpr h0
  have h1 := (wp_bind _ _ _ _).mp hb
  have h2 := (wp_bind _ _ _ _).mp h1
  have h3 := (wp_bind _ _ _ _).mp h2
  exact ((wp_assertS _ _ _).mp h3).1


open AUXLib MonadLib
open scoped MonadNotation

theorem parent_chain_valid_end {s : uf_state} {x y : Int}
    (h : parent_chain s x y) : valid s y := by
  induction h with
  | refl _ hx => exact hx
  | step _ _ _ _ _ _ ih => exact ih

theorem parent_chain_from_root {s : uf_state} {x y : Int}
    (h : parent_chain s x y) (hr : s.uf_parent x = x) : y = x := by
  induction h with
  | refl => rfl
  | step x z y hx he hc ih =>
    have hz : z = x := he.symm.trans hr
    simpa only [hz] using ih (by simpa only [hz] using hr)

theorem parent_chain_root_unique {s : uf_state} {x r1 r2 : Int}
    (h1 : parent_chain s x r1) (hr1 : s.uf_parent r1 = r1)
    (h2 : parent_chain s x r2) (hr2 : s.uf_parent r2 = r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | refl x hx => exact (parent_chain_from_root h2 hr1).symm
  | step x y r1 hx he hc ih =>
    cases h2 with
    | refl _ _ =>
      have hy : y = x := he.symm.trans hr2
      have hc' : parent_chain s x r1 := by simpa only [hy] using hc
      exact parent_chain_from_root hc' hr2
    | step _ y2 _ _ he2 hc2 =>
      have hy : y2 = y := he2.symm.trans he
      exact ih hr1 (by simpa only [hy] using hc2) hr2

theorem root_of_unique {s : uf_state} {x r1 r2 : Int}
    (h1 : root_of s x r1) (h2 : root_of s x r2) : r1 = r2 :=
  parent_chain_root_unique h1.2.1 h1.2.2.2 h2.2.1 h2.2.2.2

theorem root_chain_tail {s : uf_state} {x r : Int}
    (h : parent_chain s x r) (hr : s.uf_parent r = r)
    (hne : s.uf_parent x ≠ x) : parent_chain s (s.uf_parent x) r := by
  cases h with
  | refl => exact False.elim (hne hr)
  | step _ y _ _ he hc => rw [he]; exact hc

theorem repr_of_parent (s : uf_state) (repr_of : Int → Int) (x : Int)
    (ha : uf_abstract s repr_of) (hx : valid s x) (hne : s.uf_parent x ≠ x) :
    repr_of (s.uf_parent x) = repr_of x := by
  have hroot := ha.2.2.1 x hx
  have hp := ha.2.1.1 x hx
  exact root_of_unique (ha.2.2.1 _ hp)
    ⟨hp, root_chain_tail hroot.2.1 hroot.2.2.2 hne, hroot.2.2⟩

theorem rank_le_along_chain {s : uf_state} {x y : Int} (hi : uf_inv s)
    (hc : parent_chain s x y) : s.uf_rank x <= s.uf_rank y := by
  induction hc with
  | refl => omega
  | step x z y hx he hc ih =>
    by_cases hz : z = x
    · simpa only [hz] using ih
    · have hne : s.uf_parent x ≠ x := fun h => hz (he.symm.trans h)
      have hlt := hi.2.2 x hx hne
      rw [he] at hlt
      omega

theorem rank_lt_along_chain_to_root {s : uf_state} {x r : Int} (hi : uf_inv s)
    (hc : parent_chain s x r) (hr : s.uf_parent r = r) (hne : x ≠ r) :
    s.uf_rank x < s.uf_rank r := by
  induction hc with
  | refl => exact False.elim (hne rfl)
  | step x y r hx he hc ih =>
    by_cases hy : y = x
    · simpa only [hy] using ih hr (by simpa only [hy] using hne)
    · have hp : s.uf_parent x ≠ x := fun h => hy (he.symm.trans h)
      have hlt := hi.2.2 x hx hp
      rw [he] at hlt
      have hle := rank_le_along_chain hi hc
      omega

theorem repr_of_root (s : uf_state) (repr_of : Int → Int) (x : Int)
    (ha : uf_abstract s repr_of) (hx : valid s x) (hr : s.uf_parent x = x) :
    repr_of x = x :=
  root_of_unique (ha.2.2.1 x hx) ⟨hx, parent_chain.refl x hx, hx, hr⟩

theorem parent_chain_compress_preserve {s : uf_state} {x rx z r : Int}
    (hx : parent_chain s x rx) (hrx : s.uf_parent rx = rx)
    (hz : parent_chain s z r) (hr : s.uf_parent r = r) :
    parent_chain (set_parent_state x rx s) z r := by
  induction hz with
  | refl z hv => exact parent_chain.refl z hv
  | step z y r hv he hc ih =>
    by_cases hzx : z = x
    · subst z
      have heq := parent_chain_root_unique hx hrx (parent_chain.step x y r hv he hc) hr
      subst r
      have hvalid : valid (set_parent_state x rx s) rx := by
        change valid s rx
        exact parent_chain_valid_end hx
      refine parent_chain.step x rx rx hv ?_ (parent_chain.refl rx hvalid)
      simp only [set_parent_state, if_true]
    · refine parent_chain.step z y r hv ?_ (ih hr)
      simpa only [set_parent_state, if_neg hzx] using he

theorem uf_abstract_compress (s : uf_state) (repr_of : Int → Int) (x : Int)
    (ha : uf_abstract s repr_of) (hx : valid s x) :
    uf_abstract (set_parent_state x (repr_of x) s) repr_of := by
  refine ⟨ha.1, ⟨?_, ha.2.1.2.1, ?_⟩, ?_, ha.2.2.2⟩
  · intro a hv
    change valid s (if a = x then repr_of x else s.uf_parent a)
    by_cases he : a = x
    · rw [if_pos he]; exact (ha.1 x hx).1
    · rw [if_neg he]; exact ha.2.1.1 a hv
  · intro a hv hn
    change s.uf_rank a < s.uf_rank (if a = x then repr_of x else s.uf_parent a)
    change (if a = x then repr_of x else s.uf_parent a) ≠ a at hn
    by_cases he : a = x
    · subst a
      simp only [if_pos rfl] at hn ⊢
      have hc := ha.2.2.1 x hx
      exact rank_lt_along_chain_to_root ha.2.1 hc.2.1 hc.2.2.2 (Ne.symm hn)
    · rw [if_neg he] at hn ⊢
      exact ha.2.1.2.2 a hv hn
  · intro a hv
    have hc := ha.2.2.1 a hv
    have hcx := ha.2.2.1 x hx
    refine ⟨hv, parent_chain_compress_preserve hcx.2.1 hcx.2.2.2 hc.2.1 hc.2.2.2, hc.2.2.1, ?_⟩
    change (if repr_of a = x then repr_of x else s.uf_parent (repr_of a)) = repr_of a
    by_cases he : repr_of a = x
    · rw [if_pos he]
      have hid := (ha.1 a hv).2
      simpa only [he] using hid
    · rw [if_neg he]; exact hc.2.2.2

theorem uf_find_preserves_size (x n : Int) (repr_of : Int → Int) :
    Hoare (fun s => uf_abstract s repr_of ∧ valid s x ∧ s.uf_size = n) (uf_find x)
      (fun y s => y = repr_of x ∧ uf_abstract s repr_of ∧ s.uf_size = n) := by
  apply Hoare_BW_fix_logicv uf_find_f
    (fun a n s => uf_abstract s repr_of ∧ valid s a ∧ s.uf_size = n)
    (fun a n y s => y = repr_of a ∧ uf_abstract s repr_of ∧ s.uf_size = n) x n
  intro W ih a n
  apply (wp_Hoare_iff _ _ _).mp
  intro s hs
  rcases hs with ⟨ha, hv, hsize⟩
  have hp := ha.2.1.1 a hv
  apply (wp_bind _ _ _ _).mpr
  apply (wp_bind _ _ _ _).mpr
  apply (wp_bind _ _ _ _).mpr
  apply (wp_assertS _ _ _).mpr
  refine ⟨hv, ?_⟩
  apply (wp_get' _ _ _).mpr
  intro p he
  subst p
  apply (wp_bind _ _ _ _).mpr
  apply (wp_assertS _ _ _).mpr
  refine ⟨hp, ?_⟩
  apply (wp_ret _ _ _).mpr
  apply (wp_choice _ _ _ _).mpr
  constructor
  · apply (wp_bind _ _ _ _).mpr
    apply (wp_assume (fun _ => s.uf_parent a = a) _ s).mpr
    intro hr
    apply (wp_ret _ _ _).mpr
    exact ⟨(repr_of_root s repr_of a ha hv hr).symm, ha, hsize⟩
  · apply (wp_bind _ _ _ _).mpr
    apply (wp_assume (fun _ => s.uf_parent a ≠ a) _ s).mpr
    intro hne
    have heq := repr_of_parent s repr_of a ha hv hne
    have hrec := (wp_Hoare_iff _ _ _).mpr (ih (s.uf_parent a) n) s ⟨ha, hp, hsize⟩
    apply (wp_bind _ _ _ _).mpr
    apply wp_conseq _ _ _ ?_ s hrec
    intro y st ht
    rcases ht with ⟨hy, habs, hsz⟩
    have hya : y = repr_of a := hy.trans heq
    have hva : valid st a := by
      change 0 <= a ∧ a < st.uf_size
      change 0 <= a ∧ a < s.uf_size at hv
      change st.uf_size = n at hsz
      rw [hsz, ← hsize]
      exact hv
    have hvy : valid st y := by rw [hya]; exact (habs.1 a hva).1
    apply (wp_bind _ _ _ _).mpr
    apply (wp_bind _ _ _ _).mpr
    apply (wp_assertS _ _ _).mpr
    refine ⟨⟨hva, hvy⟩, ?_⟩
    apply (wp_update' _ _ _).mpr
    intro st' he
    subst st'
    apply (wp_ret _ _ _).mpr
    refine ⟨hya, ?_, hsz⟩
    rw [hya]
    exact uf_abstract_compress st repr_of a habs hva

theorem uf_find_correct (x : Int) : uf_find_spec x := by
  intro repr_of
  apply (wp_Hoare_iff _ _ _).mp
  intro s hs
  have h := (wp_Hoare_iff _ _ _).mpr (uf_find_preserves_size x s.uf_size repr_of) s
    ⟨hs.1, hs.2, rfl⟩
  exact wp_conseq _ _ _ (fun _ _ ht => ⟨ht.1, ht.2.1⟩) s h


open AUXLib MonadLib

theorem enum_elems_mem (n x : Int) : x ∈ enum_elems n ↔ 0 <= x ∧ x < n := by
  unfold enum_elems
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨k, hk, he⟩
    change (k : Int) = x at he
    have hk' := List.mem_range.mp hk
    omega
  · intro h
    apply List.mem_map.mpr
    refine ⟨x.toNat, List.mem_range.mpr (by omega), Int.toNat_of_nonneg h.1⟩

theorem count_if_nonnegative (l : List Int) (p : Int → Bool) : 0 <= count_if l p := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih => simp only [count_if]; split <;> omega

theorem count_if_le_length (l : List Int) (p : Int → Bool) : count_if l p <= l.length := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih => simp only [count_if, List.length_cons, Int.natCast_add, Int.natCast_one]; split <;> omega

theorem count_if_contains (l : List Int) (p : Int → Bool) (x : Int)
    (hx : x ∈ l) (hp : p x = true) : 1 <= count_if l p := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he | ht
    · subst y
      simp only [count_if, hp, if_true]
      have hn := count_if_nonnegative ys p
      omega
    · have hi := ih ht
      simp only [count_if]
      split <;> omega

theorem count_if_ext (l : List Int) (p q : Int → Bool)
    (h : ∀ x ∈ l, p x = q x) : count_if l p = count_if l q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [count_if, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem count_if_or_disjoint (l : List Int) (p q : Int → Bool)
    (h : ∀ x ∈ l, ¬ (p x = true ∧ q x = true)) :
    count_if l (fun x => p x || q x) = count_if l p + count_if l q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hd := h x (List.mem_cons_self ..)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases hp : p x <;> cases hq : q x <;>
      simp only [count_if, hp, hq, Bool.false_or, Bool.true_or, if_true, Bool.false_eq_true, if_false, ht] <;>
      first | omega | exact False.elim (hd ⟨hp,hq⟩)

theorem class_size_upper (s : uf_state) (repr_of : Int → Int) (hn : 0 <= s.uf_size) (r : Int) :
    class_size s repr_of r <= s.uf_size := by
  have h := count_if_le_length (enum_elems s.uf_size) (class_test repr_of r)
  simp only [enum_elems, List.length_map, List.length_range] at h
  simpa only [Int.toNat_of_nonneg hn] using h

theorem class_size_root_positive (s : uf_state) (repr_of : Int → Int) (r : Int)
    (hv : valid s r) (hr : repr_of r = r) : 1 <= class_size s repr_of r := by
  apply count_if_contains _ _ r ((enum_elems_mem _ _).mpr hv)
  simp only [class_test, hr, decide_true]

def link_repr (repr_of : Int → Int) (old new : Int) : Int → Int :=
  fun z => if repr_of z = old then new else repr_of z

theorem class_size_link_repr_new (s : uf_state) (repr_of : Int → Int) (old new : Int)
    (hne : old ≠ new) :
    class_size (set_parent_state old new s) (link_repr repr_of old new) new =
      class_size s repr_of old + class_size s repr_of new := by
  unfold class_size
  change count_if (enum_elems s.uf_size) _ = _
  apply Eq.trans (b := count_if (enum_elems s.uf_size) (fun z => class_test repr_of old z || class_test repr_of new z))
  · apply count_if_ext
    intro z _
    unfold class_test link_repr
    by_cases ho : repr_of z = old
    · simp only [ho, if_true, decide_true, Bool.true_or]
    · simp only [ho, if_false, decide_false, Bool.false_or]
  · apply count_if_or_disjoint
    intro z _ h
    have ho := of_decide_eq_true h.1
    have hn := of_decide_eq_true h.2
    exact hne (ho.symm.trans hn)

theorem class_size_link_repr_other (s : uf_state) (repr_of : Int → Int) (old new r : Int)
    (hn : r ≠ new) (ho : r ≠ old) :
    class_size (set_parent_state old new s) (link_repr repr_of old new) r = class_size s repr_of r := by
  apply count_if_ext
  intro z _
  unfold class_test link_repr
  by_cases hz : repr_of z = old
  · simp only [hz, if_true, Ne.symm hn, Ne.symm ho, decide_false]
  · simp only [if_neg hz]


open AUXLib MonadLib

theorem parent_chain_reroot {s : uf_state} {x p z : Int}
    (hc : parent_chain s z x) (hv : valid s p) :
    parent_chain (set_parent_state x p s) z p := by
  induction hc with
  | refl z hz =>
    refine parent_chain.step z p p hz ?_ (parent_chain.refl p hv)
    simp only [set_parent_state, if_true]
  | step z y x hz he hc ih =>
    by_cases hx : z = x
    · rw [hx] at hz ⊢
      refine parent_chain.step x p p hz ?_ (parent_chain.refl p hv)
      simp only [set_parent_state, if_true]
    · refine parent_chain.step z y p hz ?_ ih
      simpa only [set_parent_state, if_neg hx] using he

theorem parent_chain_preserve_off_root {s : uf_state} {x p z r : Int}
    (hrx : s.uf_parent x = x) (hc : parent_chain s z r) (hr : r ≠ x) :
    parent_chain (set_parent_state x p s) z r := by
  induction hc with
  | refl z hv => exact parent_chain.refl z hv
  | step z y r hz he hc ih =>
    by_cases hx : z = x
    · have hc' : parent_chain s x r := by rw [← hx]; exact parent_chain.step z y r hz he hc
      exact False.elim (hr (parent_chain_from_root hc' hrx))
    · refine parent_chain.step z y r hz ?_ (ih hr)
      simpa only [set_parent_state, if_neg hx] using he

theorem parent_chain_set_rank {s : uf_state} {x r : Int} (k v : Int)
    (hc : parent_chain s x r) : parent_chain (set_rank_state k v s) x r := by
  induction hc with
  | refl x hx => exact parent_chain.refl x hx
  | step x y r hx he hc ih => exact parent_chain.step x y r hx he ih

theorem legal_link_repr (s : uf_state) (repr_of : Int → Int) (old new : Int)
    (hl : legal s repr_of) (hv : valid s new) (hn : repr_of new = new) (hne : old ≠ new) :
    legal (set_parent_state old new s) (link_repr repr_of old new) := by
  intro a ha
  have hp := hl a ha
  unfold link_repr
  by_cases he : repr_of a = old
  · simp only [if_pos he]
    exact ⟨hv, by simp only [hn, if_neg (Ne.symm hne)]⟩
  · simp only [if_neg he]
    exact ⟨hp.1, by simp only [hp.2, if_neg he]⟩

theorem uf_models_link_root (s : uf_state) (repr_of : Int → Int) (old new : Int)
    (ha : uf_abstract s repr_of) (ho : valid s old) (hn : valid s new)
    (hro : s.uf_parent old = old) (hrn : s.uf_parent new = new) (hne : old ≠ new) :
    uf_models (set_parent_state old new s) (link_repr repr_of old new) := by
  intro a hv
  have hc := ha.2.2.1 a hv
  by_cases he : repr_of a = old
  · have hca : parent_chain s a old := by rw [← he]; exact hc.2.1
    change root_of (set_parent_state old new s) a (if repr_of a = old then new else repr_of a)
    rw [if_pos he]
    exact ⟨hv, parent_chain_reroot hca hn, hn, by simpa only [set_parent_state, if_neg (Ne.symm hne)] using hrn⟩
  · change root_of (set_parent_state old new s) a (if repr_of a = old then new else repr_of a)
    rw [if_neg he]
    exact ⟨hv, parent_chain_preserve_off_root hro hc.2.1 he, hc.2.2.1,
      by simpa only [set_parent_state, if_neg he] using hc.2.2.2⟩

theorem uf_abstract_link_delta (s : uf_state) (repr_of : Int → Int) (old new d : Int)
    (ha : uf_abstract s repr_of) (ho : valid s old) (hn : valid s new)
    (hro : s.uf_parent old = old) (hrn : s.uf_parent new = new) (hne : old ≠ new)
    (hd : 0 <= d ∧ d <= 1) (hrank : s.uf_rank old < s.uf_rank new + d) :
    uf_abstract (set_rank_state new (s.uf_rank new+d) (set_parent_state old new s))
      (link_repr repr_of old new) := by
  have hreprn := repr_of_root s repr_of new ha hn hrn
  have hrepr_old := repr_of_root s repr_of old ha ho hro
  have hl := legal_link_repr s repr_of old new ha.1 hn hreprn hne
  have hm := uf_models_link_root s repr_of old new ha ho hn hro hrn hne
  refine ⟨hl, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a hv
    change valid s (if a = old then new else s.uf_parent a)
    by_cases he : a = old
    · rw [if_pos he]; exact hn
    · rw [if_neg he]; exact ha.2.1.1 a hv
  · intro a hv
    change 0 <= (if a = new then s.uf_rank new+d else s.uf_rank a)
    by_cases he : a = new
    · rw [if_pos he]
      have hr := ha.2.1.2.1 new hn
      omega
    · rw [if_neg he]; exact ha.2.1.2.1 a hv
  · intro a hv hneq
    change (if a = old then new else s.uf_parent a) ≠ a at hneq
    change (if a = new then s.uf_rank new+d else s.uf_rank a) <
      (if (if a = old then new else s.uf_parent a) = new then s.uf_rank new+d
       else s.uf_rank (if a = old then new else s.uf_parent a))
    by_cases he : a = old
    · rw [he]
      simp only [if_true, if_neg hne]
      exact hrank
    · rw [if_neg he] at hneq ⊢
      have han : a ≠ new := by
        intro hn'; apply hneq; simpa only [hn'] using hrn
      rw [if_neg han]
      have hlt := ha.2.1.2.2 a hv hneq
      by_cases hp : s.uf_parent a = new
      · rw [if_pos hp]
        rw [hp] at hlt
        omega
      · rw [if_neg hp]; exact hlt
  · intro a hv
    have hc := hm a hv
    exact ⟨hc.1, parent_chain_set_rank new (s.uf_rank new+d) hc.2.1, hc.2.2⟩
  · intro r hv hr
    change (if r = new then s.uf_rank new+d else s.uf_rank r) <
      class_size (set_parent_state old new s) (link_repr repr_of old new) r
    by_cases he : r = new
    · rw [he, if_pos rfl, class_size_link_repr_new s repr_of old new hne]
      have hb := ha.2.2.2 new hn hreprn
      have hp := class_size_root_positive s repr_of old ho hrepr_old
      omega
    · rw [if_neg he]
      have hrold : r ≠ old := by
        intro heo
        change (if repr_of r = old then new else repr_of r) = r at hr
        rw [heo, hrepr_old, if_pos rfl] at hr
        exact hne hr.symm
      have hrepr : repr_of r = r := by
        change (if repr_of r = old then new else repr_of r) = r at hr
        split at hr
        · exact False.elim (he hr.symm)
        · exact hr
      rw [class_size_link_repr_other s repr_of old new r he hrold]
      exact ha.2.2.2 r hv hrepr

theorem set_rank_same (s : uf_state) (x : Int) : set_rank_state x (s.uf_rank x) s = s := by
  cases s with
  | mk n p r =>
    unfold set_rank_state
    congr 1
    funext z
    split
    · rename_i he; rw [he]
    · rfl

theorem uf_abstract_link_root_lt (s : uf_state) (repr_of : Int → Int) (old new : Int)
    (ha : uf_abstract s repr_of) (ho : valid s old) (hn : valid s new)
    (hro : s.uf_parent old = old) (hrn : s.uf_parent new = new) (hne : old ≠ new)
    (hrank : s.uf_rank old < s.uf_rank new) :
    uf_abstract (set_parent_state old new s) (link_repr repr_of old new) := by
  have h := uf_abstract_link_delta s repr_of old new 0 ha ho hn hro hrn hne (by omega) (by omega)
  simp only [Int.add_zero] at h
  have he : set_rank_state new (s.uf_rank new) (set_parent_state old new s) = set_parent_state old new s :=
    set_rank_same (set_parent_state old new s) new
  rw [he] at h
  exact h

theorem uf_abstract_link_root_eq (s : uf_state) (repr_of : Int → Int) (old new : Int)
    (ha : uf_abstract s repr_of) (ho : valid s old) (hn : valid s new)
    (hro : s.uf_parent old = old) (hrn : s.uf_parent new = new) (hne : old ≠ new)
    (hrank : s.uf_rank old = s.uf_rank new) :
    uf_abstract (inc_rank_state new (set_parent_state old new s)) (link_repr repr_of old new) := by
  exact uf_abstract_link_delta s repr_of old new 1 ha ho hn hro hrn hne (by omega) (by omega)


open AUXLib MonadLib
open scoped MonadNotation

theorem merge_link_repr (D : Int → Prop) (repr_of : Int → Int) (old new : Int)
    (ho : repr_of old = old) (hn : repr_of new = new) (hne : old ≠ new) :
    merge D repr_of old new (link_repr repr_of old new) := by
  intro a b _ _
  simp only [same_class, link_repr, ho, hn]
  by_cases ha : repr_of a = old <;> by_cases hb : repr_of b = old <;>
    simp only [ha, hb, if_true, if_false, hne, Ne.symm hne,
      true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false]
  all_goals first | rfl | exact eq_comm | (simpa only [Ne.symm hb, false_or] using (eq_comm : new = repr_of b ↔ repr_of b = new))

theorem merge_sym (D : Int → Prop) (repr_of repr' : Int → Int) (x y : Int)
    (h : merge D repr_of x y repr') : merge D repr_of y x repr' := by
  intro a b ha hb
  have hp := h a b ha hb
  unfold same_class at hp ⊢
  constructor <;> intro h
  · rcases hp.mp h with hc | hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inr hc)
    · exact Or.inr (Or.inl hc)
  · apply hp.mpr
    rcases h with hc | hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inr hc)
    · exact Or.inr (Or.inl hc)

theorem merge_same_class_refl (D : Int → Prop) (repr_of : Int → Int) (x y : Int)
    (h : repr_of x = repr_of y) : merge D repr_of x y repr_of := by
  intro a b _ _
  unfold same_class
  constructor
  · intro hp; exact Or.inl hp
  · rintro (hp | ⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact hp
    · exact ha.trans (h.trans hb.symm)
    · exact ha.trans (h.symm.trans hb.symm)

theorem merge_replace_repr_args (D : Int → Prop) (repr_of repr' : Int → Int) (rx ry x y : Int)
    (hx : repr_of rx = repr_of x) (hy : repr_of ry = repr_of y)
    (h : merge D repr_of rx ry repr') : merge D repr_of x y repr' := by
  intro a b ha hb
  have hp := h a b ha hb
  simpa only [same_class, hx, hy] using hp

private theorem write_link_wp (s : uf_state) (repr_of : Int → Int) (old new : Int)
    (ha : uf_abstract s repr_of) (ho : valid s old) (hn : valid s new)
    (hro : s.uf_parent old = old) (hrn : s.uf_parent new = new) (hne : old ≠ new)
    (hrank : s.uf_rank old < s.uf_rank new) :
    weakestpre (write_parent old new)
      (fun _ st => ∃ repr', uf_abstract st repr' ∧ merge (valid st) repr_of old new repr') s := by
  apply (wp_bind _ _ _ _).mpr
  apply (wp_assertS _ _ _).mpr
  refine ⟨⟨ho,hn⟩, ?_⟩
  apply (wp_update' _ _ _).mpr
  intro st he
  subst st
  exact ⟨link_repr repr_of old new,
    uf_abstract_link_root_lt s repr_of old new ha ho hn hro hrn hne hrank,
    merge_link_repr _ repr_of old new (repr_of_root s repr_of old ha ho hro)
      (repr_of_root s repr_of new ha hn hrn) hne⟩

private theorem write_bump_link_wp (s : uf_state) (repr_of : Int → Int) (old new : Int)
    (ha : uf_abstract s repr_of) (ho : valid s old) (hn : valid s new)
    (hro : s.uf_parent old = old) (hrn : s.uf_parent new = new) (hne : old ≠ new)
    (hrank : s.uf_rank old = s.uf_rank new) :
    weakestpre (write_parent old new ;; bump_rank new)
      (fun _ st => ∃ repr', uf_abstract st repr' ∧ merge (valid st) repr_of old new repr') s := by
  have hreprn := repr_of_root s repr_of new ha hn hrn
  have hb := ha.2.2.2 new hn hreprn
  have hsize : 0 <= s.uf_size := by
    have hn' : 0 <= new ∧ new < s.uf_size := hn
    omega
  have hc := class_size_upper s repr_of hsize new
  have hrge := ha.2.1.2.1 new hn
  apply (wp_bind _ _ _ _).mpr
  apply (wp_bind _ _ _ _).mpr
  apply (wp_assertS _ _ _).mpr
  refine ⟨⟨ho, hn⟩, ?_⟩
  apply (wp_update' _ _ _).mpr
  intro st he
  subst st
  apply (wp_bind _ _ _ _).mpr
  apply (wp_assertS _ _ _).mpr
  refine ⟨⟨hn, hrge, ?_⟩, ?_⟩
  · change s.uf_rank new+1 <= s.uf_size
    omega
  · apply (wp_update' _ _ _).mpr
    intro st he
    subst st
    exact ⟨link_repr repr_of old new,
      uf_abstract_link_root_eq s repr_of old new ha ho hn hro hrn hne hrank,
      merge_link_repr _ repr_of old new (repr_of_root s repr_of old ha ho hro) hreprn hne⟩

theorem union_roots_wp (s : uf_state) (repr_of : Int → Int) (rx ry : Int)
    (ha : uf_abstract s repr_of) (hx : valid s rx) (hy : valid s ry)
    (hrx : s.uf_parent rx = rx) (hry : s.uf_parent ry = ry) :
    weakestpre (uf_union_after_find_y rx ry)
      (fun _ st => ∃ repr', uf_abstract st repr' ∧ merge (valid st) repr_of rx ry repr') s := by
  apply (wp_choice _ _ _ _).mpr
  constructor
  · apply (wp_bind _ _ _ _).mpr
    apply (wp_assume (fun _ => rx = ry) _ s).mpr
    intro he
    apply (wp_ret _ _ _).mpr
    exact ⟨repr_of, ha, merge_same_class_refl _ repr_of rx ry (congrArg repr_of he)⟩
  · apply (wp_bind _ _ _ _).mpr
    apply (wp_assume (fun _ => rx ≠ ry) _ s).mpr
    intro hne
    apply (wp_bind _ _ _ _).mpr
    apply (wp_bind _ _ _ _).mpr
    apply (wp_assertS _ _ _).mpr
    refine ⟨hx, ?_⟩
    apply (wp_get' _ _ _).mpr
    intro rankx he
    subst rankx
    apply (wp_bind _ _ _ _).mpr
    apply (wp_bind _ _ _ _).mpr
    apply (wp_assertS _ _ _).mpr
    refine ⟨hy, ?_⟩
    apply (wp_get' _ _ _).mpr
    intro ranky he
    subst ranky
    apply (wp_choice _ _ _ _).mpr
    constructor
    · apply (wp_bind _ _ _ _).mpr
      apply (wp_assume (fun _ => s.uf_rank ry < s.uf_rank rx) _ s).mpr
      intro hlt
      apply wp_conseq _ _ _ ?_ s (write_link_wp s repr_of ry rx ha hy hx hry hrx (Ne.symm hne) hlt)
      rintro _ st ⟨repr', habs, hm⟩
      exact ⟨repr', habs, merge_sym _ _ _ ry rx hm⟩
    · apply (wp_choice _ _ _ _).mpr
      constructor
      · apply (wp_bind _ _ _ _).mpr
        apply (wp_assume (fun _ => s.uf_rank rx < s.uf_rank ry) _ s).mpr
        intro hlt
        exact write_link_wp s repr_of rx ry ha hx hy hrx hry hne hlt
      · apply (wp_bind _ _ _ _).mpr
        apply (wp_assume (fun _ => s.uf_rank rx = s.uf_rank ry) _ s).mpr
        intro heq
        exact write_bump_link_wp s repr_of rx ry ha hx hy hrx hry hne heq

theorem uf_union_correct (x y : Int) : uf_union_spec x y := by
  intro repr_of
  apply (wp_Hoare_iff _ _ _).mp
  intro s hs
  rcases hs with ⟨ha, hx, hy⟩
  have hfindx := (wp_Hoare_iff _ _ _).mpr (uf_find_preserves_size x s.uf_size repr_of) s ⟨ha,hx,rfl⟩
  apply (wp_bind _ _ _ _).mpr
  apply wp_conseq _ _ _ ?_ s hfindx
  intro rx s1 ht
  rcases ht with ⟨heqx, ha1, hsize1⟩
  have hx1 : valid s1 x := by change 0 <= x ∧ x < s1.uf_size; rw [hsize1]; exact hx
  have hy1 : valid s1 y := by change 0 <= y ∧ y < s1.uf_size; rw [hsize1]; exact hy
  have hfindy := (wp_Hoare_iff _ _ _).mpr (uf_find_preserves_size y s1.uf_size repr_of) s1 ⟨ha1,hy1,rfl⟩
  apply (wp_bind _ _ _ _).mpr
  apply wp_conseq _ _ _ ?_ s1 hfindy
  intro ry s2 ht
  rcases ht with ⟨heqy, ha2, hsize2⟩
  have hx2 : valid s2 x := by change 0 <= x ∧ x < s2.uf_size; rw [hsize2]; exact hx1
  have hy2 : valid s2 y := by change 0 <= y ∧ y < s2.uf_size; rw [hsize2]; exact hy1
  have hrx : repr_of rx = rx := by rw [heqx]; exact (ha2.1 x hx2).2
  have hry : repr_of ry = ry := by rw [heqy]; exact (ha2.1 y hy2).2
  have hvrx : valid s2 rx := by rw [heqx]; exact (ha2.1 x hx2).1
  have hvry : valid s2 ry := by rw [heqy]; exact (ha2.1 y hy2).1
  have hprx : s2.uf_parent rx = rx := by
    have h := (ha2.2.2.1 rx hvrx).2.2.2
    simpa only [hrx] using h
  have hpry : s2.uf_parent ry = ry := by
    have h := (ha2.2.2.1 ry hvry).2.2.2
    simpa only [hry] using h
  apply wp_conseq _ _ _ ?_ s2 (union_roots_wp s2 repr_of rx ry ha2 hvrx hvry hprx hpry)
  rintro _ st ⟨repr', habs, hm⟩
  exact ⟨repr', habs, merge_replace_repr_args _ _ _ rx ry x y (hrx.trans heqx) (hry.trans heqy) hm⟩

end SimpleC.EE.QCP_demos_LLM.union_find_err_rel_lib
