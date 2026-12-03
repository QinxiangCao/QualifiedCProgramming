-- Keep the base-slice negative instance test independent of later subgraph instances.
import GraphLib.graph_basic
import GraphLib.Syntax
import GraphLib.reachable.reachable_restricted

namespace GraphLibTests

open GraphLib SetsNotation

example : valid_NoDup_list (fun x : Nat => x ≠ 3) [1, 2, 1, 3, 2] = [1, 2] := by
  simp [valid_NoDup_list]
example (xs : List Nat) : valid_NoDup_list (fun _ => False) xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [valid_NoDup_list, ih]
example : valid_NoDup_list (fun _ : Nat => True) [1, 2, 1] = [2, 1] := by
  simp [valid_NoDup_list]
example {A : Type} (P : A -> Prop) (x : A) (xs : List A) :
    valid_NoDup_list P (x :: xs) =
      @ite (List A) (P x ∧ x ∉ valid_NoDup_list P xs) (Classical.propDecidable _)
        (x :: valid_NoDup_list P xs) (valid_NoDup_list P xs) := rfl

private structure Line where
  size : Nat

private instance : Graph Line Nat (Nat × Nat) where
  vvalid g v := v < g.size
  evalid g e := e.1 < g.size ∧ e.2 < g.size ∧ e.2 = e.1 + 1
  step_aux g e x y := e = (x, y) ∧ x < g.size ∧ y < g.size ∧ y = x + 1
private instance : GValid Line := ⟨fun _ => True⟩
private theorem lineStep (n x y : Nat) (hx : x < n) (hy : y < n) (hs : y = x + 1) :
    step_aux (Line.mk n) (x, y) x y := ⟨rfl, hx, hy, hs⟩
private instance : StepValid Line Nat (Nat × Nat) where
  step_vvalid1 := by rintro g e x y ⟨_, hx, _, _⟩; exact hx
  step_vvalid2 := by rintro g e x y ⟨_, _, hy, _⟩; exact hy
  step_evalid := by rintro g e x y ⟨rfl, hx, hy, he⟩; exact ⟨hx, hy, he⟩
private instance : NoEmptyEdge Line Nat (Nat × Nat) where
  no_empty_edge := by rintro g ⟨x, y⟩ _ h; exact ⟨x, y, rfl, h⟩
private instance : SimpleGraph Line Nat (Nat × Nat) where
  no_multiple_edge := by rintro g e1 e2 x y _ ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  no_self_loop := by rintro g e x _ ⟨_, _, _, he⟩; omega
private instance : FiniteGraph Line Nat (Nat × Nat) where
  listV g := List.range g.size ++ [99]
  finite_vertices := by
    intro g _ v hv
    exact List.mem_append_left _ (List.mem_range.mpr hv)

example : cleaned_listV (Line.mk 3) = [0, 1, 2] := by
  simp [cleaned_listV, listV, FiniteGraph.listV, vvalid, Graph.vvalid, List.range_succ,
    valid_NoDup_list]

example : edge_between_list (Line.mk 3) 0 1 = [(0, 1)] := by
  have h : (0, 1) ∈ edge_between_list (Line.mk 3) 0 1 :=
    edge_between_list_intro _ _ _ _ trivial (lineStep 3 0 1 (by decide) (by decide) rfl)
  have he : ∃ e, step_aux (Line.mk 3) e 0 1 :=
    ⟨(0, 1), lineStep 3 0 1 (by decide) (by decide) rfl⟩
  simp only [edge_between_list, dif_pos he] at h ⊢
  exact congrArg (fun e => [e]) (List.mem_singleton.mp h).symm

example : edge_between_list (Line.mk 3) 1 0 = [] := by
  simp only [edge_between_list]
  apply dif_neg
  rintro ⟨e, _, _, _, he⟩
  omega

-- The conversion lemmas are data-valued and opaque, not automatic instances.
noncomputable example {G V E : Type} [Graph G V E] [GValid G] [FiniteGraph G V E] :
    VListBijective G V E := by
  fail_if_success exact inferInstance
  exact finite_graph_vlist_bijective G V E

noncomputable example : FiniteEGraph Line Nat (Nat × Nat) := finite_graph_finite_egraph _ _ _

example (g : Line) (v : Nat) (hv : vvalid g v) :
    v ∈ @bijective_listV _ _ _ _ _ (finite_graph_vlist_bijective Line Nat (Nat × Nat)) g :=
  (@bijective_vertices _ _ _ _ _ (finite_graph_vlist_bijective Line Nat (Nat × Nat)) g trivial v).mpr hv

example : reachable (Line.mk 4) 0 3 := by
  transitivity_1n 1
  · exact ⟨(0, 1), lineStep 4 0 1 (by decide) (by decide) rfl⟩
  · transitivity_1n 2
    · exact ⟨(1, 2), lineStep 4 1 2 (by decide) (by decide) rfl⟩
    · transitivity_n1 2
      · exact ⟨0, rfl⟩
      · exact ⟨(2, 3), lineStep 4 2 3 (by decide) (by decide) rfl⟩

example : reachable (Line.mk 0) 99 99 := ⟨0, rfl⟩
example : reachable_tl (fun _ => False) (Line.mk 0) 99 99 := ⟨0, rfl⟩
example : reachable_in_eset (Line.mk 0) ∅ 99 99 := ⟨0, rfl⟩
example : ¬reachable_in_eset (Line.mk 4) ∅ 0 1 :=
  fun h => by have := reachable_in_eset_emptyset 0 1 h; contradiction
example : step_without (Line.mk 4) (2, 3) 0 1 :=
  ⟨(0, 1), lineStep 4 0 1 (by decide) (by decide) rfl, by decide⟩
example : ¬step_without (Line.mk 4) (0, 1) 0 1 := by
  rintro ⟨e, ⟨rfl, _⟩, hn⟩; exact hn rfl
example : step_tl (fun v => v ≠ 0) (Line.mk 4) 0 1 :=
  ⟨⟨(0, 1), lineStep 4 0 1 (by decide) (by decide) rfl⟩, by decide⟩
example : ¬step_tl (fun v => v = 0) (Line.mk 4) 0 1 := by
  rintro ⟨_, hp⟩; exact Nat.noConfusion hp
example : reachable_dfn_gt id 1 (Line.mk 4) 0 1 :=
  step_tl_rt _ _ _ ⟨⟨(0, 1), lineStep 4 0 1 (by decide) (by decide) rfl⟩, Nat.le_refl _⟩
example : is_bridge (Line.mk 4) (0, 1) := by
  rintro x y ⟨hpair, _, _, _⟩ hr
  cases hpair
  rcases clos_refl_trans_cases Nat (step_without (Line.mk 4) (0, 1)) hr with heq | ⟨z, ⟨e, ⟨rfl, _, _, rfl⟩, hn⟩, _⟩
  · contradiction
  · exact hn rfl

example (x y : Nat) : x = y ∨ x ≠ y := by
  destruct_equality x y

example {A : Type} (x y : A) (P : A -> Prop) (h : P x) : x = y -> P y := by
  intro heq
  destruct_equality_impl x y

example {A : Type} (x y : A) (P : Prop) (he : x = y -> P) (hn : x ≠ y -> P) : P := by
  destruct_equality x y

example {A : Type} (x y : A) : x = y ∨ x ≠ y := by
  destruct_equality x y

example {A : Type} (x y : A) (P Q : Prop) (he : x = y) (hn : x ≠ y) : P ∧ Q := by
  destruct_equality x y

-- Both unresolved branches remain usable, with equality/inequality evidence.
example {A : Type} (x y : A) : ∃ f : A -> Prop, f x ∧ f y := by
  destruct_equality x y
  · exact ⟨fun _ => True, trivial, trivial⟩
  · have _ : x ≠ y := by assumption
    exact ⟨fun _ => True, trivial, trivial⟩

example {A : Type} (_x : A) (P : Prop) (h : P) : P := by
  fail_if_success destruct_equality _x (0 : Nat)
  exact h

example {G V E : Type} [pg : Graph G V E] (g : G) :
    (match pg with | Build_Graph _ _ _ vv _ _ => vv g) = vvalid g := by
  cases pg
  rfl

#print axioms valid_NoDup_list_spec
#print axioms finite_graph_vlist_bijective
#print axioms finite_graph_finite_egraph
#print axioms reachable_vvalid
#print axioms reachable_in_eset_weaken
#print axioms reachable_in_eset_sym

end GraphLibTests
