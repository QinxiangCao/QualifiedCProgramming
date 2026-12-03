import GraphLib.reachable.reachable_restricted

namespace GraphLib.directed.rootedtree
universe u v w

class Forest (G : Type u) (V : Type v) (E : Type w) [pg : Graph G V E] [gv : GValid G]
    [stepvalid : StepValid G V E] [step_aux_unique : StepUniqueDirected G V E] : Prop where
  father_eunique : ∀ (g : G) (x1 x2 : V) (e1 e2 : E) (y : V),
    gvalid g -> step_aux g e1 x1 y -> step_aux g e2 x2 y -> e1 = e2
  no_reachable_back_edge : ∀ (g : G) (x y : V), gvalid g -> reachable g x y -> ¬step g y x

class RootedTree (G : Type u) (V : Type v) (E : Type w) [pg : Graph G V E] [gv : GValid G]
    [stepvalid : StepValid G V E] [step_aux_unique : StepUniqueDirected G V E] [forest : Forest G V E] where
  root : G -> V
  root_is_valid : ∀ (g : G), gvalid g -> vvalid g (root g)
  root_is_root : ∀ (g : G) (x : V), gvalid g -> vvalid g x -> reachable g (root g) x

@[match_pattern] abbrev Build_Forest (G : Type u) (V : Type v) (E : Type w)
    (pg : Graph G V E) (gv : GValid G) (sv : StepValid G V E) (su : StepUniqueDirected G V E) :=
  @Forest.mk G V E pg gv sv su
@[match_pattern] abbrev Build_RootedTree (G : Type u) (V : Type v) (E : Type w)
    (pg : Graph G V E) (gv : GValid G) (sv : StepValid G V E) (su : StepUniqueDirected G V E)
    (forest : Forest G V E) := @RootedTree.mk G V E pg gv sv su forest

abbrev father_eunique {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [sv : StepValid G V E] [su : StepUniqueDirected G V E] [h : Forest G V E] :=
  @Forest.father_eunique G V E pg gv sv su h
abbrev no_reachable_back_edge {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [sv : StepValid G V E] [su : StepUniqueDirected G V E] [h : Forest G V E] :=
  @Forest.no_reachable_back_edge G V E pg gv sv su h
abbrev root {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [sv : StepValid G V E] [su : StepUniqueDirected G V E] [f : Forest G V E] [h : RootedTree G V E] :=
  @RootedTree.root G V E pg gv sv su f h
abbrev root_is_valid {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [sv : StepValid G V E] [su : StepUniqueDirected G V E] [f : Forest G V E] [h : RootedTree G V E] :=
  @RootedTree.root_is_valid G V E pg gv sv su f h
abbrev root_is_root {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [sv : StepValid G V E] [su : StepUniqueDirected G V E] [f : Forest G V E] [h : RootedTree G V E] :=
  @RootedTree.root_is_root G V E pg gv sv su f h

variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]

def offspring (g : G) := reachable g
def nearest_common_ancester {g : G} (x y z : V) : Prop :=
  offspring g x y ∧ offspring g x z ∧
    (∀ w, offspring g x w -> w ≠ x -> ¬(offspring g w y ∧ offspring g w z))
def brothers {g : G} (x y z : V) : Prop := y ≠ z ∧ step g x y ∧ step g x z
def isleaf (g : G) (x : V) : Prop := ∀ y, ¬step g x y

section ForestProperties
variable [gv : GValid G] [stepvalid : StepValid G V E] [step_aux_unique : StepUniqueDirected G V E]
  [forest : Forest G V E] {g : G} {gvalid : GraphLib.gvalid g}
include forest gvalid

theorem father_vunique (x1 x2 y : V) (h1 : step g x1 y) (h2 : step g x2 y) : x1 = x2 := by
  obtain ⟨e1, h1⟩ := h1
  obtain ⟨e2, h2⟩ := h2
  have he := father_eunique g x1 x2 e1 e2 y gvalid h1 h2
  subst e2
  exact (GraphLib.step_aux_unique g e1 x1 y x2 y gvalid h1 h2).1

theorem real_offspring (y w : V) (h : offspring g y w) (hn : y ≠ w) :
    ∃ z, step g y z ∧ offspring g z w := by
  rcases reachable_1n y w h with h | h
  · exact h
  · exact (hn h).elim

theorem one_reachable_down_up (x y z : V) (h : offspring g x z) (hs : step g y z)
    (hn : x ≠ z) : offspring g x y := by
  induction h using clos_refl_trans_induction_n1 with
  | hrefl x => exact (hn rfl).elim
  | hstep x a z hxa haz _ =>
    have he := father_vunique (gvalid := gvalid) a y z haz hs
    exact he ▸ hxa

theorem offspring_one_reachable (x y z : V) (hx : offspring g x z) (hy : offspring g y z) :
    offspring g y x ∨ offspring g x y := by
  induction hy using clos_refl_trans_induction_n1 with
  | hrefl y => exact Or.inr hx
  | hstep y a z _ haz ih =>
    by_cases he : x = z
    · subst z; exact Or.inl (reachable_step_reachable y a x ‹_› haz)
    · exact ih (one_reachable_down_up (gvalid := gvalid) x a z hx haz he)

theorem offspring_partial_order (x y : V) (hxy : offspring g x y) (hyx : offspring g y x) : x = y := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨z, hxz, hzy⟩ := real_offspring (gvalid := gvalid) x y hxy hn
  exact no_reachable_back_edge g z x gvalid (reachable_trans z y x hzy hyx) hxz

theorem no_edge_refl (x y : V) (h : step g x y) : ¬step g y x :=
  no_reachable_back_edge g x y gvalid (step_rt g x y h)

theorem no_multiple_edge (x y : V) (e1 e2 : E) (h1 : step_aux g e1 x y) (h2 : step_aux g e2 x y) :
    e1 = e2 := father_eunique g x x e1 e2 y gvalid h1 h2

theorem no_self_loop (x : V) (e : E) : ¬step_aux g e x x :=
  fun h => no_edge_refl (gvalid := gvalid) x x ⟨e, h⟩ ⟨e, h⟩

theorem offspring_not_father (x y : V) (h : offspring g x y) : ¬step g y x :=
  no_reachable_back_edge g x y gvalid h

theorem reachable_without_step_offspring1 (e : E) (x y z : V) (he : step_aux g e x y)
    (hr : offspring g y z) : reachable_without g e y z := by
  induction hr using clos_refl_trans_induction_n1 with
  | hrefl y => exact ⟨0, rfl⟩
  | hstep y a z hya haz ih =>
    obtain ⟨e0, h0⟩ := haz
    apply clos_refl_trans_snoc (ih he)
    refine ⟨e0, h0, ?_⟩
    intro eq
    subst e0
    obtain ⟨rfl, rfl⟩ := GraphLib.step_aux_unique g e a z x y gvalid h0 he
    exact no_reachable_back_edge g _ _ gvalid hya ⟨e, he⟩

theorem reachable_without_step_offspring2 (e : E) (x y z : V) (he : step_aux g e x y)
    (hr : offspring g z x) : reachable_without g e z x := by
  induction hr using clos_refl_trans_induction_1n with
  | hrefl x => exact ⟨0, rfl⟩
  | hstep z a x hza hax ih =>
    obtain ⟨e0, h0⟩ := hza
    apply clos_refl_trans_cons (y := a) ?_ (ih he)
    refine ⟨e0, h0, ?_⟩
    intro eq
    subst e0
    obtain ⟨rfl, rfl⟩ := GraphLib.step_aux_unique g e z a x y gvalid h0 he
    exact no_reachable_back_edge g _ _ gvalid hax ⟨e, he⟩

theorem step_minimal (x y z : V) (hs : step g x y) (hxz : offspring g x z)
    (hzy : offspring g z y) : z = x ∨ z = y := by
  by_cases he : z = y
  · exact Or.inr he
  · exact Or.inl (offspring_partial_order (gvalid := gvalid) z x
      (one_reachable_down_up (gvalid := gvalid) z x y hzy hs he) hxz)

theorem one_reachable_up_down (x y z w : V) (hs : step g x y) (hxz : offspring g x z)
    (hn : x ≠ z) (hzw : offspring g z w) (hyw : offspring g y w) : offspring g y z := by
  rcases offspring_one_reachable (gvalid := gvalid) z y w hzw hyw with h | h
  · exact h
  · rcases step_minimal (gvalid := gvalid) x y z hs hxz h with he | he
    · exact (hn he.symm).elim
    · subst z; exact ⟨0, rfl⟩

theorem step_subtree_pair (w x y z : V) (hzw : step g z w) (hxw : offspring g x w)
    (hyx : step g y x) (hzy : offspring g z y) : w = x ∧ y = z := by
  rcases step_minimal (gvalid := gvalid) z w x hzw (reachable_step_reachable z y x hzy hyx) hxw with he | he
  · subst x; exact (offspring_not_father (gvalid := gvalid) z y hzy hyx).elim
  · subst x; exact ⟨rfl, father_vunique (gvalid := gvalid) y z w hyx hzw⟩

theorem nearest_coancester_exist' (x y z : V) (hxy : offspring g x y) (hxz : offspring g x z) :
    ∃ w, nearest_common_ancester (g := g) w y z := by
  induction hxy using clos_refl_trans_induction_1n with
  | hrefl y =>
    refine ⟨y, ⟨0, rfl⟩, hxz, ?_⟩
    intro w hyw hn hw
    exact hn (offspring_partial_order (gvalid := gvalid) w y hw.1 hyw)
  | hstep x a y hxa hay ih =>
    by_cases haz : offspring g a z
    · exact ih haz
    · refine ⟨x, clos_refl_trans_cons hxa hay, hxz, ?_⟩
      intro w hxw hn hw
      rcases offspring_one_reachable (gvalid := gvalid) w a y hw.1 hay with haw | hwa
      · exact haz (reachable_trans a w z haw hw.2)
      · have hwx := one_reachable_down_up (gvalid := gvalid) w x a hwa hxa (fun eq => haz (eq ▸ hw.2))
        exact hn (offspring_partial_order (gvalid := gvalid) w x hwx hxw)

omit gv stepvalid step_aux_unique forest gvalid in
theorem nearest_coancester_symmetric (x y z : V) (h : nearest_common_ancester (g := g) x y z) :
    nearest_common_ancester (g := g) x z y :=
  ⟨h.2.1, h.1, fun w hw hn hp => h.2.2 w hw hn ⟨hp.2, hp.1⟩⟩

theorem nearest_common_ancester_unique (x1 x2 y z : V)
    (h1 : nearest_common_ancester (g := g) x1 y z) (h2 : nearest_common_ancester (g := g) x2 y z) : x1 = x2 := by
  apply Classical.byContradiction
  intro hn
  rcases offspring_one_reachable (gvalid := gvalid) x1 x2 y h1.1 h2.1 with h | h
  · exact h2.2.2 x1 h hn ⟨h1.1, h1.2.1⟩
  · exact h1.2.2 x2 h (Ne.symm hn) ⟨h2.1, h2.2.1⟩

omit gv stepvalid step_aux_unique forest gvalid in
theorem brothers_sym (x y z : V) (h : brothers (g := g) x y z) : brothers (g := g) x z y :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem brothers_not_offspring (x y z : V) (h : brothers (g := g) z x y) : ¬offspring g x y := by
  intro hxy
  have hxz := one_reachable_down_up (gvalid := gvalid) x z y hxy h.2.2 h.1
  exact offspring_not_father (gvalid := gvalid) x z hxz h.2.1

theorem brother_ancester_relation (x y z : V) (h : brothers (g := g) x y z) :
    nearest_common_ancester (g := g) x y z := by
  refine ⟨step_rt g x y h.2.1, step_rt g x z h.2.2, ?_⟩
  intro w hxw hn hw
  rcases step_minimal (gvalid := gvalid) x y w h.2.1 hxw hw.1 with he | he
  · exact hn he
  · rcases step_minimal (gvalid := gvalid) x z w h.2.2 hxw hw.2 with he' | he'
    · exact hn he'
    · exact h.1 (he.symm.trans he')

theorem listV_not_empty [fg : FiniteGraph G V E] [rootedtree : RootedTree G V E] : listV g ≠ [] := by
  intro he
  have h := finite_vertices g gvalid (root g) (root_is_valid g gvalid)
  change root g ∈ listV g at h
  rw [he] at h
  exact List.not_mem_nil h
end ForestProperties

inductive num_of_offspring {g : G} : V -> List V -> Nat -> Prop
  | num_of_offspring_nil (u : V) : num_of_offspring (g := g) u [] 0
  | num_of_offspring_cons_reacheable (u a : V) (l : List V) (n : Nat)
      (hr : reachable g u a) (ht : num_of_offspring (g := g) u l n) : num_of_offspring (g := g) u (a :: l) (n + 1)
  | num_of_offspring_cons_no_reachable (u a : V) (l : List V) (n : Nat)
      (hr : ¬reachable g u a) (ht : num_of_offspring (g := g) u l n) : num_of_offspring (g := g) u (a :: l) n

@[match_pattern] abbrev num_of_offspring_nil {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    {g : G} := @num_of_offspring.num_of_offspring_nil G V E pg g
@[match_pattern] abbrev num_of_offspring_cons_reacheable {G : Type u} {V : Type v} {E : Type w}
    [pg : Graph G V E] {g : G} := @num_of_offspring.num_of_offspring_cons_reacheable G V E pg g
@[match_pattern] abbrev num_of_offspring_cons_no_reachable {G : Type u} {V : Type v} {E : Type w}
    [pg : Graph G V E] {g : G} := @num_of_offspring.num_of_offspring_cons_no_reachable G V E pg g

private noncomputable def offspringCount {g : G} (x : V) : List V -> Nat
  | [] => 0
  | a :: l => @ite Nat (reachable g x a) (Classical.propDecidable _)
      (offspringCount (g := g) x l + 1) (offspringCount (g := g) x l)

private theorem count_eq {g : G} {x : V} {l : List V} {n : Nat} (h : num_of_offspring (g := g) x l n) :
    offspringCount (g := g) x l = n := by
  induction h with
  | num_of_offspring_nil => rfl
  | num_of_offspring_cons_reacheable a l n hr _ ih => simp only [offspringCount, if_pos hr, ih]
  | num_of_offspring_cons_no_reachable a l n hr _ ih => simp only [offspringCount, if_neg hr, ih]

private theorem count_le {g : G} (x y : V) (l : List V) (hs : step g x y) :
    offspringCount (g := g) y l ≤ offspringCount (g := g) x l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    by_cases hy : reachable g y a
    · have hx := step_reachable_reachable x y a hs hy
      simp only [offspringCount, if_pos hy, if_pos hx]
      omega
    · simp only [offspringCount, if_neg hy]
      split <;> omega

theorem num_of_offspring_le_on_step {g : G} (x y : V) (l : List V) (n m : Nat) (hs : step g x y)
    (hy : num_of_offspring (g := g) y l n) (hx : num_of_offspring (g := g) x l m) : n ≤ m := by
  simpa only [count_eq hx, count_eq hy] using count_le x y l hs

section StrictCount
variable [gv : GValid G] [stepvalid : StepValid G V E] [step_aux_unique : StepUniqueDirected G V E]
  [forest : Forest G V E] {g : G} {gvalid : GraphLib.gvalid g}
include forest gvalid

private theorem count_lt (x y : V) (l : List V) (hs : step g x y) (hx : x ∈ l) :
    offspringCount (g := g) y l < offspringCount (g := g) x l := by
  induction l with
  | nil => exact (List.not_mem_nil hx).elim
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · have hn : ¬reachable g y x := fun hr => offspring_not_father (gvalid := gvalid) y x hr hs
      have hr : reachable g x x := ⟨0, rfl⟩
      have hl := count_le x y l hs
      simp only [offspringCount, if_neg hn, if_pos hr]
      omega
    · have hl := ih hx
      by_cases hy : reachable g y a
      · have hr := step_reachable_reachable x y a hs hy
        simp only [offspringCount, if_pos hy, if_pos hr]
        omega
      · simp only [offspringCount, if_neg hy]
        split <;> omega

theorem num_of_offspring_lt_on_step (x y : V) (l : List V) (n m : Nat) (hs : step g x y) (hin : x ∈ l)
    (hy : num_of_offspring (g := g) y l n) (hx : num_of_offspring (g := g) x l m) : n < m := by
  simpa only [count_eq hx, count_eq hy] using count_lt (gvalid := gvalid) x y l hs hin

theorem num_of_offspring_lt_for_graph [fg : FiniteGraph G V E] (x y : V) (n m : Nat) (hs : step g x y)
    (hy : num_of_offspring (g := g) y (listV g) n) (hx : num_of_offspring (g := g) x (listV g) m) : n < m :=
  num_of_offspring_lt_on_step (gvalid := gvalid) x y (listV g) n m hs
    (finite_vertices g gvalid x (step_vvalid x y hs).1) hy hx
end StrictCount

theorem non_leaf_has_positive_offspring_num {g : G} (x y : V) (l : List V) (hs : step g x y)
    (hy : y ∈ l) : ¬num_of_offspring (g := g) x l 0 := by
  have positive : 0 < offspringCount (g := g) x l := by
    induction l with
    | nil => exact (List.not_mem_nil hy).elim
    | cons a l ih =>
      rcases List.mem_cons.mp hy with rfl | hy
      · simp only [offspringCount, if_pos (step_rt g x y hs)]
        omega
      · have ht := ih hy
        simp only [offspringCount]
        split <;> omega
  intro h
  have := count_eq h
  omega

theorem num_of_offspring_is_bounded {g : G} (l : List V) :
    ∃ bound, ∀ x n, num_of_offspring (g := g) x l n -> n ≤ bound := by
  refine ⟨l.length, ?_⟩
  intro x n h
  induction h with
  | num_of_offspring_nil => exact Nat.le_refl 0
  | num_of_offspring_cons_reacheable a l n _ _ ih => simp only [List.length_cons]; omega
  | num_of_offspring_cons_no_reachable a l n _ _ ih => simp only [List.length_cons]; omega

theorem num_of_offspring_exists {g : G} (x : V) (l : List V) : ∃ n, num_of_offspring (g := g) x l n := by
  induction l with
  | nil => exact ⟨0, num_of_offspring_nil x⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := ih
    by_cases hr : reachable g x a
    · exact ⟨n + 1, num_of_offspring_cons_reacheable x a l n hr hn⟩
    · exact ⟨n, num_of_offspring_cons_no_reachable x a l n hr hn⟩

section TreeInduction
variable [gv : GValid G] [stepvalid : StepValid G V E] [step_aux_unique : StepUniqueDirected G V E]
  [forest : Forest G V E] {g : G} {gvalid : GraphLib.gvalid g}
  [fg : FiniteGraph G V E] [rootedtree : RootedTree G V E]
include forest gvalid fg rootedtree

theorem parent_relation_is_well_founded : WellFounded (fun (x y : V) => step g y x) := by
  apply Subrelation.wf (r := fun x y => offspringCount (g := g) x (listV g) < offspringCount (g := g) y (listV g))
    ?_ (InvImage.wf (fun x => offspringCount (g := g) x (listV g)) Nat.lt_wfRel.wf)
  intro x y hs
  exact count_lt (gvalid := gvalid) y x (listV g) hs
    (finite_vertices g gvalid y (step_vvalid y x hs).1)

theorem rooted_tree_induction_bottom_up (P : V -> Prop)
    (h : ∀ v, (∀ u, step g v u -> P u) -> P v) (v : V) : P v :=
  (parent_relation_is_well_founded (gvalid := gvalid)).induction v h

omit fg in
theorem rooted_tree_induction_top_down (P : V -> Prop) (hr : P (root g))
    (hs : ∀ x, P x -> ∀ y, step g x y -> P y) (v : V) (hv : vvalid g v) : P v := by
  have propagate : ∀ (x y : V), reachable g x y -> P x -> P y := by
    intro x y h hx
    induction h using clos_refl_trans_induction_n1 with
    | hrefl x => exact hx
    | hstep x a y _ hay ih => exact hs a (ih hx) y hay
  exact propagate (root g) v (root_is_root g v gvalid hv) hr
end TreeInduction

end GraphLib.directed.rootedtree
