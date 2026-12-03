import GraphLib.reachable.vpath
import GraphLib.reachable.epath
import AUXLib.SetoidRewrite

namespace GraphLibTests.PathGroupBehavior

open GraphLib AUXLib MaxMinLib

abbrev Edge := Nat × Nat
structure Trail (G : Type) where
  fst : Nat
  snd : List (Edge × Nat)

section Model

variable {G : Type} [pg : Graph G Nat Edge] [gv : GValid G]

def validFrom (g : G) : Nat -> List (Edge × Nat) -> Prop
  | _, [] => True
  | u, (e, v) :: xs => step_aux g e u v ∧ validFrom g v xs

def finish : Nat -> List (Edge × Nat) -> Nat
  | u, [] => u
  | _, (_, v) :: xs => finish v xs

private theorem finish_spec (u : Nat) (xs : List (Edge × Nat)) :
    some (finish u xs) = ListLib.tl_error (u :: xs.map Prod.snd) := by
  induction xs generalizing u with
  | nil => rfl
  | cons a xs ih =>
      simpa [finish, ListLib.tl_error, AUXLib.tl_error] using ih a.2

omit gv in
private theorem valid_append (g : G) (u : Nat) (xs ys : List (Edge × Nat)) :
    validFrom g u (xs ++ ys) ↔ validFrom g u xs ∧ validFrom g (finish u xs) ys := by
  induction xs generalizing u with
  | nil => simp [validFrom, finish]
  | cons a xs ih =>
      rcases a with ⟨e, v⟩
      simp only [List.cons_append, validFrom, finish, ih, and_assoc]

omit gv in
private theorem valid_nth (g : G) (xs : List (Edge × Nat)) (u : Nat)
    (h : validFrom g u xs) (n x y : Nat) (e : Edge) (hn : n < xs.length)
    (he : (xs.map Prod.fst)[n]? = some e)
    (hx : (u :: xs.map Prod.snd)[n]? = some x)
    (hy : (u :: xs.map Prod.snd)[n + 1]? = some y) : step_aux g e x y := by
  induction xs generalizing u n with
  | nil => simp at hn
  | cons a xs ih =>
      rcases a with ⟨f, v⟩
      cases n with
      | zero =>
          simp only [List.map_cons, List.getElem?_cons_zero, Nat.zero_add,
            List.getElem?_cons_succ] at he hx hy
          cases Option.some.inj he
          cases Option.some.inj hx
          cases Option.some.inj hy
          exact h.1
      | succ n =>
          exact ih v h.2 n (Nat.lt_of_succ_lt_succ hn)
            (by simpa only [List.map_cons, List.getElem?_cons_succ] using he)
            (by simpa only [List.map_cons, List.getElem?_cons_succ] using hx)
            (by simpa only [List.map_cons, List.getElem?_cons_succ, Nat.succ_add] using hy)

instance paths : Path G Nat Edge (Trail G) where
  path_valid g a := validFrom g a.1 a.2
  vertex_in_path a := a.1 :: a.2.map Prod.snd
  head a := a.1
  head_valid _ _ _ := rfl
  tail a := finish a.1 a.2
  tail_valid _ a _ := finish_spec a.1 a.2
  edge_in_path a := a.2.map Prod.fst
  vpath_iff_epath g a h := by
    constructor
    · simp
    · intro n x y e hn he hx hy
      exact valid_nth g a.2 a.1 h n x y e (by simpa using hn.2) he hx hy

instance empties : EmptyPath G Nat Edge (Trail G) paths where
  empty_path u := ⟨u, []⟩
  empty_path_valid _ _ := trivial
  empty_path_vertex _ := rfl

instance singles : SinglePath G Nat Edge (Trail G) paths where
  single_path u v e := ⟨u, [(e, v)]⟩
  single_path_valid _ _ _ _ h := ⟨h, trivial⟩
  single_path_vertex _ _ _ := rfl
  single_path_edge _ _ _ := rfl

instance concats : ConcatPath G Nat Edge (Trail G) paths where
  concat_path a b := ⟨a.1, a.2 ++ b.2⟩
  concat_path_valid g a b ha hb hc := by
    change finish a.1 a.2 = b.1 at hc
    change validFrom g b.1 b.2 at hb
    exact (valid_append g a.1 a.2 b.2).mpr ⟨ha, by simpa only [hc] using hb⟩
  concat_path_vertex a b := by simp [paths, List.map_append]
  concat_path_edge a b := List.map_append

noncomputable instance consInd : PathInd1n.{0,0,0,0,0} G Nat Edge (Trail G) paths empties singles concats where
  path_ind1n g X h0 hs a ha := by
    rcases a with ⟨u, xs⟩
    exact List.rec (motive := fun xs => ∀ u, validFrom g u xs -> X ⟨u, xs⟩)
      (fun u _ => h0 u)
      (fun a xs ih u h => hs u a.2 a.1 ⟨a.2, xs⟩ h.1 h.2 rfl (ih a.2 h.2)) xs u ha

end Model

inductive DWorld | enabled | disabled

instance directedGraph : Graph DWorld Nat Edge where
  vvalid _ _ := True
  evalid g _ := g = .enabled
  step_aux g e u v := g = .enabled ∧ e = (u, v)

instance directedValid : GValid DWorld where
  gvalid _ := True

instance directedUnique : StepUniqueDirected DWorld Nat Edge where
  step_aux_unique _ _ _ _ _ _ _ h1 h2 := Prod.mk.inj (h1.2.symm.trans h2.2)

instance directedUniqueUndirected : StepUniqueUndirected DWorld Nat Edge where
  step_aux_unique_undirected g e a b c d hg h1 h2 :=
    Or.inl (GraphLib.step_aux_unique g e a b c d hg h1 h2)

local notation "EP" => valid_epath (P := Trail DWorld)
local notation "VP" => valid_vpath (P := Trail DWorld)
local notation "TH" => is_epath_through_vset (P := Trail DWorld)

private theorem directed_step (u v : Nat) : step_aux DWorld.enabled (u, v) u v := ⟨rfl, rfl⟩

private theorem chain : EP DWorld.enabled 0 [(0, 1), (1, 2)] 2 :=
  valid_epath_cons DWorld.enabled 0 (0, 1) [(1, 2)] 1 2 (directed_step 0 1)
    (valid_epath_single DWorld.enabled 1 2 (1, 2) (directed_step 1 2))

example : VP DWorld.enabled 0 [0, 1, 2] 2 :=
  valid_vpath_cons DWorld.enabled 0 1 [1, 2] 2 ⟨(0, 1), directed_step 0 1⟩
    (single_vpath_valid DWorld.enabled 1 2 ⟨(1, 2), directed_step 1 2⟩)

example : ¬ VP DWorld.enabled 0 [] 0 := fun h => valid_vpath_not_nil _ _ _ _ h rfl
example : VP DWorld.disabled 3 [3] 3 := valid_vpath_empty _ _
example : ¬ EP DWorld.enabled 0 [] 1 := by
  intro h
  have := valid_epath_nil_inv _ _ _ h
  omega
example : ¬ EP DWorld.enabled 0 [(1, 2)] 2 := by
  intro h
  have he := valid_epath_single_inv _ _ _ _ h
  have : (1, 2) = (0, 2) := he.2
  cases this
example : ¬ EP DWorld.enabled 0 [(0, 1), (2, 3)] 3 := by
  intro h
  rcases valid_epath_cons_inv _ _ _ _ _ h with ⟨z, hs, hr⟩
  have hz : 1 = z := (Prod.mk.inj hs.2).2
  subst z
  have he := valid_epath_single_inv _ _ _ _ hr
  have : (2, 3) = (1, 3) := he.2
  cases this

example : reachable DWorld.enabled 0 2 := valid_epath_reachable _ _ _ _ chain
example : reachable_without DWorld.enabled (2, 3) 0 2 :=
  valid_epath_reachable_without _ _ _ _ _ chain (by decide)
example : ∃ es, EP DWorld.enabled 0 es 2 ∧ (2, 3) ∉ es :=
  reachable_without_valid_epath _ _ _ _
    (valid_epath_reachable_without _ _ _ _ _ chain (by decide))
example : ∃ x y e, x < 2 ∧ ¬ y < 2 ∧ step_aux DWorld.enabled e x y ∧ e ∈ [(0, 1), (1, 2)] :=
  valid_epath_cross (fun x => x < 2) _ _ _ _ (by decide) (by decide) chain

private theorem cycle : EP DWorld.enabled 0 [(0, 1), (1, 0), (0, 1)] 1 :=
  valid_epath_cons _ _ _ _ _ _ (directed_step 0 1)
    (valid_epath_cons _ _ _ _ _ _ (directed_step 1 0)
      (valid_epath_single _ _ _ _ (directed_step 0 1)))

private theorem vertex_cycle : VP DWorld.enabled 0 [0, 1, 0, 1] 1 :=
  valid_vpath_cons DWorld.enabled 0 1 [1, 0, 1] 1 ⟨(0, 1), directed_step 0 1⟩
    (valid_vpath_cons DWorld.enabled 1 0 [0, 1] 1 ⟨(1, 0), directed_step 1 0⟩
      (single_vpath_valid DWorld.enabled 0 1 ⟨(0, 1), directed_step 0 1⟩))

example : VP DWorld.enabled 0 [0, 1] 1 :=
  valid_vpath_remove_cycle _ _ _ [] 0 [1] [1] vertex_cycle

example : ∃ vs, is_simple_vpath (P := Trail DWorld) DWorld.enabled 0 vs 1 :=
  valid_vpath_simple _ _ _ _ vertex_cycle

example : ∃ es, is_simple_epath (P := Trail DWorld) DWorld.enabled 0 es 1 :=
  valid_epath_simple_directed _ (g_valid := trivial) _ _ _ cycle
example : ∃ es, is_simple_epath (P := Trail DWorld) DWorld.enabled 0 es 1 ∧ Forall (fun e => e.1 ≤ 1) es :=
  valid_epath_simple_Forall (pg := directedGraph) DWorld.enabled
    (step_aux_unique_undirected := fun _ _ _ _ _ h1 h2 =>
      Or.inl (Prod.mk.inj (h1.2.symm.trans h2.2))) _ _ _ _ cycle
    (.cons (by decide) (.cons (by decide) (.cons (by decide) .nil)))

private theorem middle : TH DWorld.enabled 0 [(0, 1), (1, 2)] 2 (fun x => x = 1) :=
  is_epath_through_vset_app (g_valid := trivial) _ _ 1 _ _ _
    (is_epath_through_vset_single _ _ _ _ _ (directed_step 0 1))
    (is_epath_through_vset_single _ _ _ _ _ (directed_step 1 2)) rfl

example : ¬ TH DWorld.enabled 0 [(0, 1), (1, 2)] 2 (fun _ => False) := by
  intro h
  exact h.2 [(0, 1)] [(1, 2)] 1 (by simp) (by simp) rfl
    (valid_epath_single _ _ _ _ (directed_step 0 1))

example : ∃ x, x = 1 ∧ TH DWorld.enabled 0 [(0, 1)] x (fun x => x = 1) ∧
    TH DWorld.enabled x [(1, 2)] 2 (fun x => x = 1) :=
  is_epath_through_vset_app_inv _ _ _ _ _ middle (by simp) (by simp)

example : ∃ pre mid suf, TH DWorld.enabled 0 pre 1 (fun _ => False) ∧
    TH DWorld.enabled 1 suf 2 (fun _ => False) ∧
    TH DWorld.enabled 1 mid 1 (Sets.union (fun _ => False) (Sets.singleton 1)) ∧
    [(0, 1), (1, 2)] = pre ++ (mid ++ suf) := by
  have hm : TH DWorld.enabled 0 [(0, 1), (1, 2)] 2
      (Sets.union (fun _ => False) (Sets.singleton 1)) :=
    is_epath_through_vset_subset _ _ _ _ _ _ middle (fun _ hx => Or.inr hx.symm)
  rcases is_epath_through_vset_split (g_valid := trivial) _ _ _ _ 1 hm with hn | hs
  · exact (hn.2 [(0, 1)] [(1, 2)] 1 (by simp) (by simp) rfl
      (valid_epath_single _ _ _ _ (directed_step 0 1))).elim
  · exact hs

example : ∃ x p1 p2, TH DWorld.enabled 0 p1 x (fun x => x = 1) ∧ x ≠ 1 ∧
    EP DWorld.enabled x p2 2 ∧ [(0, 1), (1, 2)] = p1 ++ p2 :=
  is_epath_through_vset_greedy_cut (g_valid := trivial) _ _ _ _ chain (by decide)

instance weights : EdgeWeight DWorld Edge where
  weight _ e := if e = (1, 2) then none else some ((e.2 : Int) - (e.1 : Int))

example : epath_weight DWorld.enabled ([] : List Edge) = some 0 := rfl
example : epath_weight DWorld.enabled [(1, 0)] = some (-1) := rfl
example : epath_weight DWorld.enabled [(0, 1), (1, 0)] = some 0 := rfl
example : epath_weight DWorld.enabled [(0, 1), (1, 2)] = none := rfl
example : epath_weight DWorld.enabled [(1, 2), (2, 0)] = none := rfl
example : path_weight DWorld.enabled (⟨0, [((0, 1), 1), ((1, 2), 2)]⟩ : Trail DWorld) = none := rfl
example : interior [0, 1, 2] = [1] := rfl
example : interior ([] : List Nat) = [] := rfl
example : interior [0] = [] := rfl
example : interior [0, 1] = [] := rfl

private theorem disabled_path (x : Nat) (es : List Edge) (y : Nat) (h : EP DWorld.disabled x es y) :
    es = [] ∧ x = y := by
  cases es with
  | nil => exact ⟨rfl, valid_epath_nil_inv _ _ _ h⟩
  | cons e es =>
      rcases valid_epath_cons_inv _ _ _ _ _ h with ⟨_, hs, _⟩
      cases hs.1

example : min_value_weight_epath (P := Trail DWorld) DWorld.disabled 0 1 none := by
  right
  refine ⟨?_, rfl⟩
  intro es h
  have := (disabled_path _ _ _ h).2
  omega

private theorem empty_min : min_value_weight_epath (P := Trail DWorld) DWorld.disabled 0 0 (some 0) := by
  left
  refine ⟨⟨[], ⟨valid_epath_empty _ _, ?_⟩, rfl⟩, trivial⟩
  intro es h
  rcases disabled_path _ _ _ h with ⟨rfl, _⟩
  exact Int.le_refl 0

example : ¬ min_value_weight_epath (P := Trail DWorld) DWorld.disabled 0 0 none := by
  intro h
  have := min_value_weight_epath_unique _ _ _ _ empty_min h
  cases this

example (S T : Nat -> Prop) (h : Sets.equiv S T)
    (hp : TH DWorld.enabled 0 [(0, 1), (1, 2)] 2 S) :
    TH DWorld.enabled 0 [(0, 1), (1, 2)] 2 T := by
  rel_rw [← h]
  exact hp

example (S T : Nat -> Prop) (h : Sets.equiv S T)
    (hp : min_value_weight_epath_in_vset (P := Trail DWorld) DWorld.disabled 0 0 S (some 0)) :
    min_value_weight_epath_in_vset (P := Trail DWorld) DWorld.disabled 0 0 T (some 0) := by
  rel_rw [← h]
  exact hp

inductive UWorld | graph

instance undirectedGraph : Graph UWorld Nat Edge where
  vvalid _ _ := True
  evalid _ _ := True
  step_aux _ e x y := e = (x, y) ∨ e = (y, x)

instance undirectedValid : GValid UWorld where
  gvalid _ := True

instance undirected : UndirectedGraph UWorld Nat Edge where
  step_sym _ _ _ _ h := h.symm

local notation "UEP" => valid_epath (P := Trail UWorld)

private theorem backtrack : UEP UWorld.graph 0 [(0, 1), (0, 1)] 0 :=
  valid_epath_cons _ _ _ _ _ _ (Or.inl rfl) (valid_epath_single _ _ _ _ (Or.inr rfl))

example : UEP UWorld.graph 0 [(0, 1), (0, 1)].reverse 0 := valid_epath_rev _ _ _ _ backtrack
example : ∃ es, UEP UWorld.graph 0 es 0 ∧ es.length < 2 ∧ ∀ e, e ∈ es -> e ∈ [(0, 1), (0, 1)] := by
  apply valid_epath_shorten_cycle UWorld.graph
    (step_aux_unique_undirected := ?_) 0 0 [] (0, 1) [] [] backtrack
  intro e a b c d h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (Prod.mk.inj (h1.symm.trans h2))
  · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨ha, hb⟩
    exact Or.inr ⟨ha, hb.symm⟩
  · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨hb, ha⟩
    exact Or.inr ⟨ha, hb.symm⟩
  · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨hb, ha⟩
    exact Or.inl ⟨ha, hb⟩

end GraphLibTests.PathGroupBehavior
