import GraphLib.examples.tarjan

set_option warningAsError true

namespace GraphLibTests.TarjanBehavior
open GraphLib GraphLib.examples.tarjan GraphLib.directed.rootedtree GraphLib.directed.dfstree
open MaxMinLib

private abbrev t : RootedTreeType Nat Nat :=
  Build_RootedTreeType Nat Nat (fun x => x ≤ 1) 0 (fun _ => 0) (fun x => if x = 1 then some 0 else none) [0,1]
private abbrev graph (parallel : Bool) : OriginalGraphType Nat Nat :=
  Build_OriginalGraphType Nat Nat (fun x => x ≤ 1) (fun e => e = 0 ∨ parallel = true ∧ e = 1)
    (fun _ => 0) (fun _ => 1) [0,1]
private theorem tv : gvalid t := by
  constructor
  · rfl
  · intro x hx hn
    have : x = 1 := by change x ≤ 1 at hx; change x ≠ 0 at hn; omega
    subst x; exact ⟨0, rfl⟩
  · intro x y hx hy he
    change x ≤ 1 at hx
    change y ≤ 1 at hy
    change (if x = 1 then some 0 else none) = (if y = 1 then some 0 else none) at he
    split at he <;> split at he <;> simp_all <;> omega
  · decide
  · intro x _; exact Nat.zero_le 1
  · intro x hx
    change x ≤ 1 at hx
    have h : x = 0 ∨ x = 1 := by omega
    rcases h with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, 1, rfl, rfl⟩
  · intro x hx
    change x ≤ 1 at hx
    change x ∈ [0,1]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
private theorem gv (b : Bool) : gvalid (graph b) := by
  constructor
  · intro _ _; exact Nat.zero_le 1
  · intro _ _; exact Nat.le_refl 1
  · intro x hx
    change x ≤ 1 at hx
    change x ∈ [0,1]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
private theorem edge01 : step_aux t 0 0 1 := ⟨by decide, by decide, rfl, rfl⟩
private theorem treeStep (x y e : Nat) (h : step_aux t e x y) : x = 0 ∧ y = 1 ∧ e = 0 := by
  have hx : 0 = x := h.vp
  have he : (if y = 1 then some 0 else none) = some e := h.ve
  split at he
  · exact ⟨hx.symm, ‹y = 1›, (Option.some.inj he).symm⟩
  · cases he
private theorem sub (b : Bool) : subgraph t (graph b) := by
  intro x y e h
  obtain ⟨rfl, rfl, rfl⟩ := treeStep x y e h
  exact ⟨Nat.zero_le 1, Nat.le_refl 1, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
private theorem numbering : dfn_valid t id := by
  rintro x y ⟨e, he⟩
  obtain ⟨rfl, rfl, _⟩ := treeStep x y e he
  decide
private theorem noCross (b : Bool) : no_cross_edge (graph b) t := by
  rintro x y _ _ ⟨e, he⟩
  rcases he.original_vH with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · change 0 = x at hx; change 1 = y at hy; subst x; subst y
    exact Or.inl (step_rt t 0 1 ⟨0, edge01⟩)
  · change 0 = y at hy; change 1 = x at hx; subst x; subst y
    exact Or.inr (step_rt t 0 1 ⟨0, edge01⟩)
private theorem visited (b : Bool) : reachable_visited (graph b) t := by
  intro x hx
  by_cases he : 0 = x
  · subst x; exact Nat.zero_le 1
  · exact (reachable_vvalid 0 x he hx).2
private theorem leafOnly (x : Nat) (h : offspring t 1 x) : x = 1 := by
  rcases reachable_1n 1 x h with ⟨z, ⟨e, he⟩, _⟩ | he
  · have := (treeStep 1 z e he).1; contradiction
  · exact he.symm
private def low (b : Bool) (x : Nat) : Nat := if b then 0 else x
private theorem lowCorrect (b : Bool) : is_low (graph b) t id (low b) := by
  intro x hx
  have hx : x ≤ 1 := hx
  have hx' : x = 0 ∨ x = 1 := by omega
  rcases hx' with rfl | rfl
  · refine ⟨0, ⟨Or.inl ⟨0, rfl⟩, fun z _ => Nat.zero_le z⟩, ?_⟩
    cases b <;> rfl
  · cases b with
    | false =>
        refine ⟨1, ⟨Or.inl ⟨0, rfl⟩, ?_⟩, rfl⟩
        intro z hz
        rcases hz with hz | ⟨a, ha, e, he, hn⟩
        · exact Nat.le_of_eq (leafOnly z hz).symm
        · have he0 : e = 0 := he.original_ve.elim id (fun h => Bool.noConfusion h.1)
          subst e
          exact (hn ⟨1, by decide, rfl⟩).elim
    | true =>
        refine ⟨0, ⟨Or.inr ⟨1, ⟨0, rfl⟩, 1, ?_, ?_⟩, fun z _ => Nat.zero_le z⟩, rfl⟩
        · exact ⟨by decide, by decide, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨x, _, hx⟩
          change (if x = 1 then some 0 else none) = some 1 at hx
          split at hx <;> cases hx

-- The same tree edge is a bridge without a parallel edge, and is not a bridge with one.
example : is_bridge (graph false) 0 :=
  (GraphLib.examples.tarjan.tarjan (graph false) (gv false) t tv (sub false) id numbering (low false)
    (nocross := noCross false) (low_valid := lowCorrect false) 0 1 0 edge01).mpr (by decide)
example : ¬is_bridge (graph true) 0 := by
  intro h
  have := (GraphLib.examples.tarjan.tarjan (graph true) (gv true) t tv (sub true) id numbering (low true)
    (nocross := noCross true) (low_valid := lowCorrect true) 0 1 0 edge01).mp h
  change 0 < 0 at this
  omega
example : ¬is_bridge (graph true) 1 := by
  apply tarjan_trivial (graph true) (gv true) t tv (sub true) id numbering 1
  · exact ⟨0, 1, ⟨by decide, by decide, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩, ⟨0, rfl⟩⟩
  · exact visited true
  · rintro ⟨x, _, hx⟩
    change (if x = 1 then some 0 else none) = some 1 at hx
    split at hx <;> cases hx
example : ¬step t 0 0 := by
  rintro ⟨e, he⟩
  exact (by decide : (0 : Nat) ≠ 1) (treeStep 0 0 e he).2.1
example : low_valid (graph false) t id (low false) := by
  intro x hx
  have hx' : x = 0 ∨ x = 1 := by change x ≤ 1 at hx; omega
  rcases hx' with rfl | rfl
  · refine ⟨0, ⟨Or.inr ⟨0, ⟨Or.inr rfl, fun z _ => Nat.zero_le z⟩, rfl⟩, fun n _ => Nat.zero_le n⟩, rfl⟩
  · refine ⟨1, ⟨Or.inr ⟨1, ⟨Or.inr rfl, ?_⟩, rfl⟩, ?_⟩, rfl⟩
    · rintro z (⟨e, he, hn⟩ | hz)
      · have he0 : e = 0 := he.original_ve.elim id (fun h => Bool.noConfusion h.1)
        subst e; exact (hn ⟨1, by decide, rfl⟩).elim
      · exact Nat.le_of_eq hz
    · rintro n (⟨z, ⟨hz, _⟩, _⟩ | ⟨z, ⟨hz, _⟩, he⟩)
      · obtain ⟨e, hs⟩ := hz; have := (treeStep 1 z e hs).1; contradiction
      · rcases hz with ⟨e, hs, hn⟩ | hz
        · have he0 : e = 0 := hs.original_ve.elim id (fun h => Bool.noConfusion h.1)
          subst e; exact (hn ⟨1, by decide, rfl⟩).elim
        · change 1 = z at hz; subst z; exact Nat.le_of_eq he
end GraphLibTests.TarjanBehavior
