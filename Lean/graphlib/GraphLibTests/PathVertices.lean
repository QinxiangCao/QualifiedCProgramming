import GraphLib.reachable.path

namespace GraphLibTests.PathVertices

open GraphLib

noncomputable section

universe r

abbrev Trail := Nat × List Nat

instance graph : Graph Bool Nat Unit where
  vvalid _ _ := True
  evalid enabled _ := enabled = true
  step_aux enabled _ u v := enabled = true ∧ v = u + 1

instance valid : GValid Bool where
  gvalid _ := True

def validFrom (enabled : Bool) : Nat -> List Nat -> Prop
  | _, [] => True
  | u, v :: vs => step_aux enabled () u v ∧ validFrom enabled v vs

def finish : Nat -> List Nat -> Nat
  | u, [] => u
  | _, v :: vs => finish v vs

private theorem finish_spec (u : Nat) (vs : List Nat) :
    some (finish u vs) = ListLib.tl_error (u :: vs) := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih =>
      simpa [ListLib.tl_error, AUXLib.tl_error, finish] using ih v

private theorem valid_append (enabled : Bool) (u : Nat) (xs ys : List Nat) :
    validFrom enabled u (xs ++ ys) ↔
      validFrom enabled u xs ∧ validFrom enabled (finish u xs) ys := by
  induction xs generalizing u with
  | nil => simp [validFrom, finish]
  | cons v vs ih => simp only [List.cons_append, validFrom, finish, ih, and_assoc]

private theorem valid_nth (enabled : Bool) (vs : List Nat) (u : Nat)
    (h : validFrom enabled u vs) (n x y : Nat) (hn : n < vs.length)
    (hx : (u :: vs)[n]? = some x) (hy : (u :: vs)[n + 1]? = some y) :
    step_aux enabled () x y := by
  induction vs generalizing u n with
  | nil => simp at hn
  | cons v vs ih =>
      cases n with
      | zero =>
          simp only [List.getElem?_cons_zero, Nat.zero_add, List.getElem?_cons_succ] at hx hy
          cases Option.some.inj hx
          cases Option.some.inj hy
          exact h.1
      | succ n =>
          apply ih v h.2 n
          · simpa using hn
          · simpa using hx
          · simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hy

private theorem valid_unique (enabled : Bool) (u : Nat) (xs ys : List Nat)
    (hx : validFrom enabled u xs) (hy : validFrom enabled u ys)
    (hl : xs.length = ys.length) : xs = ys := by
  induction xs generalizing u ys with
  | nil => simpa using hl.symm
  | cons x xs ih =>
      cases ys with
      | nil => simp at hl
      | cons y ys =>
          have he : x = y := hx.1.2.trans hy.1.2.symm
          subst y
          exact congrArg (List.cons x) (ih x ys hx.2 hy.2 (by simpa using hl))

instance paths : Path Bool Nat Unit Trail where
  path_valid enabled a := validFrom enabled a.1 a.2
  vertex_in_path a := a.1 :: a.2
  head a := a.1
  head_valid _ _ _ := rfl
  tail a := finish a.1 a.2
  tail_valid _ a _ := finish_spec a.1 a.2
  edge_in_path a := List.replicate a.2.length ()
  vpath_iff_epath enabled a h := by
    constructor
    · simp
    · intro n x y e hn _ hx hy
      cases e
      exact valid_nth enabled a.2 a.1 h n x y (by simpa using hn.2) hx hy

instance empties : EmptyPath Bool Nat Unit Trail paths where
  empty_path v := (v, [])
  empty_path_valid _ _ := trivial
  empty_path_vertex _ := rfl

instance singles : SinglePath Bool Nat Unit Trail paths where
  single_path u v _ := (u, [v])
  single_path_valid _ _ _ e h := by cases e; exact ⟨h, trivial⟩
  single_path_vertex _ _ _ := rfl
  single_path_edge _ _ e := by cases e; rfl

instance concats : ConcatPath Bool Nat Unit Trail paths where
  concat_path a b := (a.1, a.2 ++ b.2)
  concat_path_valid enabled a b ha hb hc := by
    change finish a.1 a.2 = b.1 at hc
    change validFrom enabled b.1 b.2 at hb
    apply (valid_append enabled a.1 a.2 b.2).mpr
    exact ⟨ha, by simpa only [hc] using hb⟩
  concat_path_vertex _ _ := rfl
  concat_path_edge a b := by
    change List.replicate (a.2 ++ b.2).length () =
      List.replicate a.2.length () ++ List.replicate b.2.length ()
    rw [List.length_append, List.replicate_append_replicate]

instance extensional : PathExtensionality Bool Nat Unit Trail paths where
  path_ext enabled a b ha hb hh he := by
    rcases a with ⟨u, xs⟩
    rcases b with ⟨v, ys⟩
    change u = v at hh
    subst v
    have hl : xs.length = ys.length := by
      have := congrArg List.length he
      simpa [paths] using this
    exact congrArg (Prod.mk u) (valid_unique enabled u xs ys ha hb hl)

def consInd : PathInd1n.{0,0,0,0,r} Bool Nat Unit Trail paths empties singles concats where
  path_ind1n enabled X h0 hs a ha := by
    rcases a with ⟨u, vs⟩
    exact List.rec (motive := fun vs => ∀ u, validFrom enabled u vs -> X (u, vs))
      (fun u _ => h0 u)
      (fun v vs ih u h => hs u v () (v, vs) h.1 h.2 rfl (ih v h.2)) vs u ha

def snocInd : PathIndn1.{0,0,0,0,r} Bool Nat Unit Trail paths empties singles concats where
  path_indn1 enabled X h0 hs a ha := by
    rcases a with ⟨u, vs⟩
    let f : ∀ rs : List Nat, ∀ u, validFrom enabled u rs.reverse -> X (u, rs.reverse) :=
      List.rec (fun u _ => h0 u) (fun v rs ih u h => by
        have h' : validFrom enabled u (rs.reverse ++ [v]) := by simpa using h
        have parts := (valid_append enabled u rs.reverse [v]).mp h'
        simpa only [List.reverse_cons] using
          hs (finish u rs.reverse) v () (u, rs.reverse) parts.2.1 parts.1 rfl (ih u parts.1))
    simpa only [List.reverse_reverse] using f vs.reverse u (by simpa using ha)

section Cons

local instance : PathInd1n.{0,0,0,0,0} Bool Nat Unit Trail paths empties singles concats := consInd

example : (build_1npath_via_ind1n true ((2, []) : Trail) (by trivial)).val = DestructBase1n 2 := rfl
example : (build_1npath_via_ind1n true ((0, [1]) : Trail) (by exact ⟨⟨rfl, rfl⟩, trivial⟩)).val =
    DestructStep1n (1, []) 0 1 () := rfl
example : (build_1npath_via_ind1n true ((0, [1, 2, 3]) : Trail)
    (by exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩)).val =
    DestructStep1n (1, [2, 3]) 0 1 () := rfl
example : (build_n1path_via_ind1n true ((2, []) : Trail) (by trivial)).val = DestructBasen1 2 := rfl
example : (build_n1path_via_ind1n true ((0, [1]) : Trail) (by exact ⟨⟨rfl, rfl⟩, trivial⟩)).val =
    DestructStepn1 (0, []) 0 1 () := rfl
example : (build_n1path_via_ind1n true ((0, [1, 2, 3]) : Trail)
    (by exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩)).val =
    DestructStepn1 (0, [1, 2]) 2 3 () := rfl

end Cons

section Snoc

local instance : PathIndn1.{0,0,0,0,0} Bool Nat Unit Trail paths empties singles concats := snocInd

example : (build_n1path_via_indn1 true ((2, []) : Trail) (by trivial)).val = DestructBasen1 2 := rfl
example : (build_n1path_via_indn1 true ((0, [1]) : Trail) (by exact ⟨⟨rfl, rfl⟩, trivial⟩)).val =
    DestructStepn1 (0, []) 0 1 () := rfl
example : (build_n1path_via_indn1 true ((0, [1, 2, 3]) : Trail)
    (by exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩)).val =
    DestructStepn1 (0, [1, 2]) 2 3 () := rfl
example : (build_1npath_via_indn1 true ((2, []) : Trail) (by trivial)).val = DestructBase1n 2 := rfl
example : (build_1npath_via_indn1 true ((0, [1]) : Trail) (by exact ⟨⟨rfl, rfl⟩, trivial⟩)).val =
    DestructStep1n (1, []) 0 1 () := rfl
example : (build_1npath_via_indn1 true ((0, [1, 2, 3]) : Trail)
    (by exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩)).val =
    DestructStep1n (1, [2, 3]) 0 1 () := rfl

end Snoc

example : (head ((0, [1, 2, 3]) : Trail), tail ((0, [1, 2, 3]) : Trail)) = (0, 3) := rfl
example : path_valid false (empty_path 4 : Trail) := empty_path_valid false 4
example : ¬ step_aux true () 1 1 := by change ¬ (true = true ∧ 1 = 1 + 1); decide
example : ¬ step_aux false () 0 1 := by change ¬ (false = true ∧ 1 = 0 + 1); decide
example : ¬ path_valid true ((0, [2]) : Trail) := by
  simp [path_valid, validFrom, step_aux]
example : ¬ path_valid false ((0, [1]) : Trail) := by
  simp [path_valid, validFrom, step_aux]
example : path_valid true (concat_path ((0, [1]) : Trail) (1, [2, 3])) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩
example : ¬ path_valid true (concat_path ((0, [1]) : Trail) (5, [6])) := by
  simp [path_valid, paths, validFrom, step_aux, graph, concat_path, concats]
example : (concat_path ((0, [1]) : Trail) (1, [2, 3])) = (0, [1, 2, 3]) := rfl

end

end GraphLibTests.PathVertices
