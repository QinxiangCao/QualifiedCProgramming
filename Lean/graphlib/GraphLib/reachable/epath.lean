import GraphLib.reachable.reachable_restricted
import GraphLib.reachable.Zweight
import ListLib.General.NoDup

namespace GraphLib

open AUXLib MaxMinLib

universe u v w p

section Paths

variable {G : Type u} {V : Type v} {E : Type w}
  [pg : Graph G V E] [gv : GValid G] {P : Type p} [path : Path G V E P]

def valid_epath (g : G) (x : V) (es : List E) (y : V) : Prop :=
  ∃ a : P, path_valid g a ∧ edge_in_path a = es ∧ head a = x ∧ tail a = y

local notation "EP" => valid_epath (P := P)

variable [emptypath : EmptyPath G V E P path]

theorem valid_epath_empty (g : G) (x : V) : EP g x [] x := by
  have ha := empty_path_valid g x (P := P)
  refine ⟨empty_path x, ha, empty_path_edge g x, ?_, ?_⟩
  · have hh := head_valid g (empty_path x : P) ha
    rw [empty_path_vertex] at hh
    exact Option.some.inj hh
  · have ht := tail_valid g (empty_path x : P) ha
    rw [empty_path_vertex] at ht
    exact Option.some.inj ht

omit emptypath in
theorem valid_epath_nil_inv (g : G) (x y : V) (h : EP g x [] y) : x = y := by
  rcases h with ⟨a, ha, he, hh, ht⟩
  have hl := (vpath_iff_epath g a ha).vpath_iff_epath_length
  rw [he] at hl
  have h1 := head_valid g a ha
  have h2 := tail_valid g a ha
  rw [hh] at h1
  rw [ht] at h2
  cases hv : vertex_in_path a with
  | nil => simp [hv] at hl
  | cons z zs =>
      cases zs with
      | nil =>
          rw [hv] at h1 h2
          exact (Option.some.inj h1).trans (Option.some.inj h2).symm
      | cons _ _ => simp [hv] at hl

variable [singlepath : SinglePath G V E P path]

omit emptypath in
theorem valid_epath_single (g : G) (x y : V) (e : E) (h : step_aux g e x y) : EP g x [e] y := by
  have ha := single_path_valid g x y e h (P := P)
  refine ⟨single_path x y e, ha, single_path_edge x y e, ?_, ?_⟩
  · have hh := head_valid g (single_path x y e : P) ha
    rw [single_path_vertex] at hh
    exact Option.some.inj hh
  · have ht := tail_valid g (single_path x y e : P) ha
    rw [single_path_vertex] at ht
    exact Option.some.inj ht

omit emptypath singlepath in
theorem valid_epath_single_inv (g : G) (x y : V) (e : E) (h : EP g x [e] y) :
    step_aux g e x y := by
  rcases h with ⟨a, ha, he, hh, ht⟩
  have hs := vpath_iff_epath g a ha
  have hl := hs.vpath_iff_epath_length
  rw [he] at hl
  have h1 := head_valid g a ha
  have h2 := tail_valid g a ha
  rw [hh] at h1
  rw [ht] at h2
  apply hs.vpath_iff_epath_step 0 x y e ⟨Nat.zero_le _, by simp [he]⟩ (by simp [he])
  · simpa only [List.head?_eq_getElem?] using h1.symm
  · change some y = (vertex_in_path a)[(vertex_in_path a).length - 1]? at h2
    simpa only [hl] using h2.symm

variable [concatpath : ConcatPath G V E P path]

omit emptypath singlepath in
theorem valid_epath_app (g : G) (x : V) (es : List E) (y : V) (fs : List E) (z : V)
    (h1 : EP g x es y) (h2 : EP g y fs z) : EP g x (es ++ fs) z := by
  rcases h1 with ⟨a, ha, rfl, hah, hat⟩
  rcases h2 with ⟨b, hb, rfl, hbh, hbt⟩
  have hc := hat.trans hbh.symm
  exact ⟨concat_path a b, concat_path_valid g a b ha hb hc, concat_path_edge a b,
    (path_concat_head_elim g a b ha hb hc).trans hah,
    (path_concat_tail_elim g a b ha hb hc).trans hbt⟩

variable [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]

theorem valid_epath_cons_inv (g : G) (x : V) (e : E) (es : List E) (z : V)
    (h : EP g x (e :: es) z) : ∃ y, step_aux g e x y ∧ EP g y es z := by
  rcases h with ⟨a, ha, he, hh, ht⟩
  have hs := destruct_1n_spec g a ha
  change path_cons_spec g a (destruct_1n_path g a ha) at hs
  cases hd : destruct_1n_path g a ha with
  | DestructBase1n b =>
      rw [hd] at hs
      change a = empty_path b at hs
      subst a
      rw [empty_path_edge g] at he
      cases he
  | DestructStep1n b x' y' f =>
      rw [hd] at hs
      change path_valid g b ∧ head b = y' ∧ step_aux g f x' y' ∧
        a = concat_path (single_path x' y' f) b at hs
      rcases hs with ⟨hb, hbh, hf, rfl⟩
      rw [concat_path_edge, single_path_edge] at he
      rcases List.cons.inj he with ⟨rfl, hedges⟩
      have hsv := single_path_valid g x' y' f hf (P := P)
      have hsh := head_valid g (single_path x' y' f : P) hsv
      have hst := tail_valid g (single_path x' y' f : P) hsv
      rw [single_path_vertex] at hsh hst
      have hc := (Option.some.inj hst).trans hbh.symm
      have hx : x' = x := (Option.some.inj hsh).symm.trans
        ((path_concat_head_elim g _ _ hsv hb hc).symm.trans hh)
      exact ⟨y', hx ▸ hf, b, hb, hedges, hbh,
        (path_concat_tail_elim g _ _ hsv hb hc).symm.trans ht⟩

theorem valid_epath_app_inv (g : G) (x : V) (es fs : List E) (z : V)
    (h : EP g x (es ++ fs) z) : ∃ y, EP g x es y ∧ EP g y fs z := by
  induction es generalizing x with
  | nil => exact ⟨x, valid_epath_empty g x, h⟩
  | cons e es ih =>
      rcases valid_epath_cons_inv g x e (es ++ fs) z h with ⟨b, hs, hr⟩
      rcases ih b hr with ⟨y, hpre, hpost⟩
      exact ⟨y, valid_epath_app g x [e] b es y (valid_epath_single g x b e hs) hpre, hpost⟩

omit destruct1npath emptypath in
theorem valid_epath_cons (g : G) (x : V) (e : E) (es : List E) (y z : V)
    (hs : step_aux g e x y) (h : EP g y es z) : EP g x (e :: es) z :=
  valid_epath_app g x [e] y es z (valid_epath_single g x y e hs) h

omit destruct1npath emptypath in
theorem valid_epath_snoc (g : G) (x : V) (es : List E) (y z : V) (e : E)
    (h : EP g x es y) (hs : step_aux g e y z) : EP g x (es ++ [e]) z :=
  valid_epath_app g x es y [e] z h (valid_epath_single g y z e hs)

theorem valid_epath_snoc_inv (g : G) (x : V) (es : List E) (e : E) (z : V)
    (h : EP g x (es ++ [e]) z) : ∃ y, EP g x es y ∧ step_aux g e y z := by
  rcases valid_epath_app_inv g x es [e] z h with ⟨y, hpre, hpost⟩
  exact ⟨y, hpre, valid_epath_single_inv g y z e hpost⟩

theorem valid_epath_ind_1n (g : G) (X : V -> List E -> V -> Prop)
    (hbase : ∀ y, X y [] y)
    (hind : ∀ x y e es z, step_aux g e x y -> EP g y es z -> X y es z -> X x (e :: es) z)
    (x : V) (es : List E) (y : V) (h : EP g x es y) : X x es y := by
  induction es generalizing x y with
  | nil =>
      cases valid_epath_nil_inv g x y h
      exact hbase x
  | cons e es ih =>
      rcases valid_epath_cons_inv g x e es y h with ⟨z, hs, hr⟩
      exact hind x z e es y hs hr (ih z y hr)

theorem valid_epath_ind_n1 (g : G) (X : V -> List E -> V -> Prop)
    (hbase : ∀ y, X y [] y)
    (hind : ∀ x es y z e, EP g x es y -> X x es y -> step_aux g e y z -> X x (es ++ [e]) z)
    (x : V) (es : List E) (y : V) (h : EP g x es y) : X x es y := by
  have aux : ∀ rs : List E, ∀ a b, EP g a rs.reverse b -> X a rs.reverse b := by
    intro rs
    induction rs with
    | nil =>
        intro a b hab
        cases valid_epath_nil_inv g a b hab
        exact hbase a
    | cons e rs ih =>
        intro a b hab
        rw [List.reverse_cons] at hab ⊢
        rcases valid_epath_snoc_inv g a rs.reverse e b hab with ⟨c, hp, hs⟩
        exact hind a rs.reverse c b e hp (ih a c hp) hs
  simpa only [List.reverse_reverse] using aux es.reverse x y (by simpa using h)

theorem valid_epath_inv_n1 (g : G) (x : V) (es : List E) (y : V) (h : EP g x es y) :
    (x = y ∧ es = []) ∨ ∃ rest z e, es = rest ++ [e] ∧ EP g x rest z ∧ step_aux g e z y := by
  apply valid_epath_ind_n1 g _ (fun _ => Or.inl ⟨rfl, rfl⟩) _ x es y h
  intro a qs b c e hp _ hs
  exact Or.inr ⟨qs, b, e, rfl, hp, hs⟩

theorem valid_epath_inv_1n (g : G) (x : V) (es : List E) (y : V) (h : EP g x es y) :
    (x = y ∧ es = []) ∨ ∃ e z rest, es = e :: rest ∧ step_aux g e x z ∧ EP g z rest y := by
  cases es with
  | nil => exact Or.inl ⟨valid_epath_nil_inv g x y h, rfl⟩
  | cons e es =>
      rcases valid_epath_cons_inv g x e es y h with ⟨z, hs, hr⟩
      exact Or.inr ⟨e, z, es, rfl, hs, hr⟩

theorem valid_epath_reachable (g : G) (x : V) (es : List E) (y : V) (h : EP g x es y) :
    reachable g x y := by
  apply valid_epath_ind_1n g (fun a _ b => reachable g a b) _ _ x es y h
  · intro a
    exact ⟨0, rfl⟩
  · intro a b e _ c hs _ hr
    exact step_reachable_reachable a b c ⟨e, hs⟩ hr

theorem valid_epath_reachable_without (g : G) (x y : V) (es : List E) (e : E)
    (h : EP g x es y) (hn : e ∉ es) : reachable_without g e x y := by
  induction es generalizing x with
  | nil =>
      cases valid_epath_nil_inv g x y h
      exact ⟨0, rfl⟩
  | cons f es ih =>
      rcases valid_epath_cons_inv g x f es y h with ⟨z, hs, hr⟩
      transitivity_1n z
      · exact ⟨f, hs, fun heq => hn (by simp [heq])⟩
      · exact ih z hr (fun he => hn (List.mem_cons_of_mem f he))

omit destruct1npath in
theorem reachable_valid_epath (g : G) (x y : V) (h : reachable g x y) : ∃ es, EP g x es y := by
  change clos_refl_trans (step g) x y at h
  induction h using clos_refl_trans_induction_1n with
  | hrefl a => exact ⟨[], valid_epath_empty g a⟩
  | hstep a b c hs _ ih =>
      rcases hs with ⟨e, he⟩
      rcases ih with ⟨es, hp⟩
      exact ⟨e :: es, valid_epath_cons g a e es b c he hp⟩

omit destruct1npath in
theorem reachable_without_valid_epath (g : G) (x y : V) (e : E)
    (h : reachable_without g e x y) : ∃ es, EP g x es y ∧ e ∉ es := by
  change clos_refl_trans (fun a b => ∃ f, step_aux g f a b ∧ e ≠ f) x y at h
  induction h using clos_refl_trans_induction_1n with
  | hrefl a => exact ⟨[], valid_epath_empty g a, by simp⟩
  | hstep a b c hs _ ih =>
      rcases hs with ⟨f, hf, hne⟩
      rcases ih with ⟨es, hp, hn⟩
      exact ⟨f :: es, valid_epath_cons g a f es b c hf hp, by simp [hne, hn]⟩

theorem valid_epath_rev [undirected : UndirectedGraph G V E]
    (g : G) (x : V) (es : List E) (y : V) (h : EP g x es y) : EP g y es.reverse x := by
  apply valid_epath_ind_n1 g (fun a qs b => EP g b qs.reverse a) _ _ x es y h
  · intro a
    exact valid_epath_empty g a
  · intro a qs b c e _ ih hs
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] using
      valid_epath_cons g c e qs.reverse b a (step_sym g e b c hs) ih

theorem valid_epath_cross (Q : V -> Prop) (g : G) (x y : V) (es : List E)
    (hx : Q x) (hy : ¬ Q y) (h : EP g x es y) :
    ∃ a b e, Q a ∧ ¬ Q b ∧ step_aux g e a b ∧ e ∈ es := by
  classical
  induction es generalizing x with
  | nil => exact (hy (valid_epath_nil_inv g x y h ▸ hx)).elim
  | cons e es ih =>
      rcases valid_epath_cons_inv g x e es y h with ⟨z, hs, hr⟩
      by_cases hz : Q z
      · rcases ih z hz hr with ⟨a, b, f, ha, hb, hf, hm⟩
        exact ⟨a, b, f, ha, hb, hf, List.mem_cons_of_mem e hm⟩
      · exact ⟨x, z, e, hx, hz, hs, List.mem_cons_self⟩

def is_simple_epath (g : G) (x : V) (es : List E) (y : V) : Prop := EP g x es y ∧ es.Nodup

theorem valid_epath_shorten_cycle (g : G)
    {step_aux_unique_undirected : ∀ e x1 y1 x2 y2, step_aux g e x1 y1 -> step_aux g e x2 y2 ->
      (x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ x2 = y1)}
    (x y : V) (l1 : List E) (e : E) (l2 l3 : List E)
    (h : EP g x (l1 ++ (e :: (l2 ++ e :: l3))) y) :
    ∃ qs, EP g x qs y ∧ qs.length < (l1 ++ (e :: (l2 ++ e :: l3))).length ∧
      ∀ f, f ∈ qs -> f ∈ l1 ++ (e :: (l2 ++ e :: l3)) := by
  rcases valid_epath_app_inv g x l1 (e :: l2 ++ e :: l3) y (by
    simpa only [List.append_assoc, List.cons_append] using h) with ⟨a, h1, hr⟩
  rcases valid_epath_cons_inv g a e (l2 ++ e :: l3) y hr with ⟨b, hs1, hr⟩
  rcases valid_epath_app_inv g b l2 (e :: l3) y hr with ⟨c, _, hr⟩
  rcases valid_epath_cons_inv g c e l3 y hr with ⟨d, hs2, h3⟩
  rcases step_aux_unique_undirected e a b c d hs1 hs2 with ⟨_, hbd⟩ | ⟨had, _⟩
  · refine ⟨l1 ++ e :: l3, valid_epath_app g x l1 a (e :: l3) y h1
      (valid_epath_cons g a e l3 b y hs1 (hbd.symm ▸ h3)), ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      omega
    · intro f hf
      grind only [List.mem_append, List.mem_cons]
  · refine ⟨l1 ++ l3, valid_epath_app g x l1 a l3 y h1 (had.symm ▸ h3), ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      omega
    · intro f hf
      grind only [List.mem_append, List.mem_cons]

theorem valid_epath_simple (g : G)
    {step_aux_unique_undirected : ∀ e x1 y1 x2 y2, step_aux g e x1 y1 -> step_aux g e x2 y2 ->
      (x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ x2 = y1)}
    (x : V) (es : List E) (y : V) (h : EP g x es y) :
    ∃ qs, is_simple_epath (P := P) g x qs y := by
  classical
  have aux : ∀ n, ∀ xs : List E, xs.length = n -> EP g x xs y ->
      ∃ qs, is_simple_epath (P := P) g x qs y := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro xs hn hx
        by_cases hd : xs.Nodup
        · exact ⟨xs, hx, hd⟩
        · rcases ListLib.Nodup_exists_repetition xs hd with ⟨e, l1, l2, l3, rfl⟩
          simp only [List.append_assoc, List.cons_append] at hn hx
          rcases valid_epath_shorten_cycle g (step_aux_unique_undirected := step_aux_unique_undirected)
            x y l1 e l2 l3 hx with ⟨qs, hq, hlt, _⟩
          exact ih qs.length (by omega) qs rfl hq
  exact aux es.length es rfl h

theorem valid_epath_simple_directed (g : G) [undirected : StepUniqueUndirected G V E]
    {g_valid : gvalid g} (x : V) (es : List E) (y : V) (h : EP g x es y) :
    ∃ qs, is_simple_epath (P := P) g x qs y :=
  valid_epath_simple g (step_aux_unique_undirected := fun e a b c d hs ht =>
    GraphLib.step_aux_unique_undirected g e a b c d g_valid hs ht) x es y h

theorem valid_epath_simple_Forall (g : G)
    {step_aux_unique_undirected : ∀ e x1 y1 x2 y2, step_aux g e x1 y1 -> step_aux g e x2 y2 ->
      (x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ x2 = y1)}
    (eset : E -> Prop) (x : V) (es : List E) (y : V) (h : EP g x es y) (hf : Forall eset es) :
    ∃ qs, is_simple_epath (P := P) g x qs y ∧ Forall eset qs := by
  classical
  have aux : ∀ n, ∀ xs : List E, xs.length = n -> EP g x xs y -> Forall eset xs ->
      ∃ qs, is_simple_epath (P := P) g x qs y ∧ Forall eset qs := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro xs hn hx hall
        by_cases hd : xs.Nodup
        · exact ⟨xs, ⟨hx, hd⟩, hall⟩
        · rcases ListLib.Nodup_exists_repetition xs hd with ⟨e, l1, l2, l3, rfl⟩
          simp only [List.append_assoc, List.cons_append] at hn hx hall
          rcases valid_epath_shorten_cycle g (step_aux_unique_undirected := step_aux_unique_undirected)
            x y l1 e l2 l3 hx with ⟨qs, hq, hlt, hsub⟩
          exact ih qs.length (by omega) qs rfl hq
            (Forall.iff_forall_mem.mpr (fun f hm => hall.mem (hsub f hm)))
  exact aux es.length es rfl h hf

def is_epath_through_exactly_vset (g : G) (x : V) (es : List E) (y : V) (vset : V -> Prop) : Prop :=
  EP g x es y ∧ ∀ z, vset z ↔ ∃ p1 p2, p1 ≠ [] ∧ p2 ≠ [] ∧
    EP g x p1 z ∧ EP g z p2 y ∧ p1 ++ p2 = es

def is_epath_through_vset (g : G) (x : V) (es : List E) (y : V) (S : V -> Prop) : Prop :=
  EP g x es y ∧ ∀ p1 p2 z, p1 ≠ [] -> p2 ≠ [] -> es = p1 ++ p2 -> EP g x p1 z -> S z

local notation "TH" => is_epath_through_vset (P := P)

omit emptypath singlepath concatpath destruct1npath in
instance is_epath_through_vset_Proper :
    Proper (Eq ==> Eq ==> Eq ==> Eq ==> Sets.equiv ==> Iff) (is_epath_through_vset (P := P)) where
  proper := by
    intro g1 g2 hg x1 x2 hx es1 es2 he y1 y2 hy S1 S2 hS
    cases hg; cases hx; cases he; cases hy
    have hset : S1 = S2 := funext (fun z => propext (hS z))
    cases hset
    rfl

omit singlepath concatpath destruct1npath in
theorem is_epath_through_vset_nil (g : G) (x : V) (S : V -> Prop) : TH g x [] x S := by
  refine ⟨valid_epath_empty g x, ?_⟩
  intro p1 p2 z hp1 _ heq _
  have hl := congrArg List.length heq
  have hp := List.length_pos_iff.mpr hp1
  simp only [List.length_nil, List.length_append] at hl
  omega

omit emptypath concatpath destruct1npath in
theorem is_epath_through_vset_single (g : G) (x y : V) (e : E) (S : V -> Prop)
    (h : step_aux g e x y) : TH g x [e] y S := by
  refine ⟨valid_epath_single g x y e h, ?_⟩
  intro p1 p2 z hp1 hp2 heq _
  have hl := congrArg List.length heq
  have h1 := List.length_pos_iff.mpr hp1
  have h2 := List.length_pos_iff.mpr hp2
  simp only [List.length_cons, List.length_nil, List.length_append] at hl
  omega

omit emptypath singlepath concatpath destruct1npath in
theorem is_epath_through_vset_subset (g : G) (x : V) (es : List E) (y : V) (S1 S2 : V -> Prop)
    (h : TH g x es y S1) (hsub : Sets.included S1 S2) : TH g x es y S2 :=
  ⟨h.1, fun p1 p2 z hp1 hp2 heq hp => hsub z (h.2 p1 p2 z hp1 hp2 heq hp)⟩

variable [step_aux_unique : StepUniqueDirected G V E] {g : G} {g_valid : gvalid g}

include g_valid

omit path emptypath singlepath concatpath destruct1npath in
theorem step_aux_unique_end (x : V) (e : E) (y1 y2 : V)
    (h1 : step_aux g e x y1) (h2 : step_aux g e x y2) : y1 = y2 :=
  (GraphLib.step_aux_unique g e x y1 x y2 g_valid h1 h2).2

omit path emptypath singlepath concatpath destruct1npath in
theorem step_aux_unique_start (x1 x2 : V) (e : E) (y : V)
    (h1 : step_aux g e x1 y) (h2 : step_aux g e x2 y) : x1 = x2 :=
  (GraphLib.step_aux_unique g e x1 y x2 y g_valid h1 h2).1

theorem valid_epath_unique_end (x : V) (es : List E) (y1 y2 : V)
    (h1 : EP g x es y1) (h2 : EP g x es y2) : y1 = y2 := by
  induction es generalizing x with
  | nil => exact (valid_epath_nil_inv g x y1 h1).symm.trans (valid_epath_nil_inv g x y2 h2)
  | cons e es ih =>
      rcases valid_epath_cons_inv g x e es y1 h1 with ⟨z1, hs1, hr1⟩
      rcases valid_epath_cons_inv g x e es y2 h2 with ⟨z2, hs2, hr2⟩
      have hz := step_aux_unique_end (g_valid := g_valid) x e z1 z2 hs1 hs2
      subst z2
      exact ih z1 hr1 hr2

theorem valid_epath_unique_start (x1 x2 : V) (es : List E) (y : V)
    (h1 : EP g x1 es y) (h2 : EP g x2 es y) : x1 = x2 := by
  cases es with
  | nil => exact (valid_epath_nil_inv g x1 y h1).trans (valid_epath_nil_inv g x2 y h2).symm
  | cons e es =>
      rcases valid_epath_cons_inv g x1 e es y h1 with ⟨z1, hs1, _⟩
      rcases valid_epath_cons_inv g x2 e es y h2 with ⟨z2, hs2, _⟩
      exact (GraphLib.step_aux_unique g e x1 z1 x2 z2 g_valid hs1 hs2).1

theorem is_epath_through_vset_app (x : V) (es : List E) (m : V) (fs : List E) (y : V) (S : V -> Prop)
    (h1 : TH g x es m S) (h2 : TH g m fs y S) (hm : S m) : TH g x (es ++ fs) y S := by
  classical
  refine ⟨valid_epath_app g x es m fs y h1.1 h2.1, ?_⟩
  intro q1 q2 z hq1 hq2 heq hp
  rcases ListLib.app_eq_app es fs q1 q2 heq with ⟨mid, hpre, hpost⟩ | ⟨mid, hpre, hpost⟩
  · by_cases hn : mid = []
    · subst mid
      simp only [List.append_nil] at hpre
      have hz := valid_epath_unique_end (g_valid := g_valid) x q1 z m hp (hpre ▸ h1.1)
      exact hz.symm ▸ hm
    · exact h1.2 q1 mid z hq1 hn hpre hp
  · by_cases hn : mid = []
    · subst mid
      simp only [List.append_nil] at hpre
      have hz := valid_epath_unique_end (g_valid := g_valid) x es z m (hpre ▸ hp) h1.1
      exact hz.symm ▸ hm
    · rcases valid_epath_app_inv g x es mid z (hpre ▸ hp) with ⟨b, hb, hz⟩
      have hbm := valid_epath_unique_end (g_valid := g_valid) x es b m hb h1.1
      subst b
      exact h2.2 mid q2 z hn hq2 hpost hz

theorem is_epath_through_vset_union (x : V) (es : List E) (m : V) (fs : List E) (y : V) (S : V -> Prop)
    (h1 : TH g x es m S) (h2 : TH g m fs y S) :
    TH g x (es ++ fs) y (Sets.union S (Sets.singleton m)) := by
  have hsub : Sets.included S (Sets.union S (Sets.singleton m)) := fun _ h => Or.inl h
  exact is_epath_through_vset_app (g_valid := g_valid) x es m fs y _
    (is_epath_through_vset_subset g x es m _ _ h1 hsub)
    (is_epath_through_vset_subset g m fs y _ _ h2 hsub) (Or.inr rfl)

theorem is_epath_through_vset_cons (x : V) (e : E) (z : V) (es : List E) (y : V) (S : V -> Prop)
    (h : TH g z es y S) (hz : S z) (hs : step_aux g e x z) : TH g x (e :: es) y S :=
  is_epath_through_vset_app (g_valid := g_valid) x [e] z es y S
    (is_epath_through_vset_single g x z e S hs) h hz

theorem is_epath_through_vset_split (x : V) (es : List E) (y : V) (S : V -> Prop) (k : V)
    (h : TH g x es y (Sets.union S (Sets.singleton k))) :
    TH g x es y S ∨ ∃ pre mid suf,
      TH g x pre k S ∧ TH g k suf y S ∧ TH g k mid k (Sets.union S (Sets.singleton k)) ∧
        es = pre ++ (mid ++ suf) := by
  classical
  induction es generalizing x with
  | nil =>
      cases valid_epath_nil_inv g x y h.1
      exact Or.inl (is_epath_through_vset_nil g y S)
  | cons e es ih =>
      rcases valid_epath_cons_inv g x e es y h.1 with ⟨z, hs, hr⟩
      cases es with
      | nil =>
          cases valid_epath_nil_inv g z y hr
          exact Or.inl (is_epath_through_vset_single g x y e S hs)
      | cons f es =>
          have hz : S z ∨ k = z := h.2 [e] (f :: es) z (by simp) (by simp) rfl
            (valid_epath_single g x z e hs)
          have htail : TH g z (f :: es) y (Sets.union S (Sets.singleton k)) := by
            refine ⟨hr, ?_⟩
            intro q1 q2 b hn1 hn2 heq hp
            exact h.2 (e :: q1) q2 b (by simp) hn2 (by rw [heq]; rfl)
              (valid_epath_cons g x e q1 z b hs hp)
          rcases ih z htail with ht | ⟨pre, mid, suf, hp, hf, hm, heq⟩
          · rcases hz with hz | rfl
            · exact Or.inl (is_epath_through_vset_cons (g_valid := g_valid) x e z _ y S ht hz hs)
            · exact Or.inr ⟨[e], [], f :: es, is_epath_through_vset_single g x k e S hs,
                ht, is_epath_through_vset_nil g k _, rfl⟩
          · rcases hz with hz | rfl
            · refine Or.inr ⟨e :: pre, mid, suf,
                is_epath_through_vset_cons (g_valid := g_valid) x e z pre k S hp hz hs,
                hf, hm, ?_⟩
              rw [heq]
              rfl
            · refine Or.inr ⟨[e], pre ++ mid, suf, is_epath_through_vset_single g x k e S hs,
                hf, ?_, ?_⟩
              · exact is_epath_through_vset_app (g_valid := g_valid) k pre k mid k _
                  (is_epath_through_vset_subset g k pre k S _ hp (fun _ hh => Or.inl hh)) hm (Or.inr rfl)
              · rw [heq]
                simp only [List.append_assoc, List.singleton_append]

theorem is_epath_through_vset_greedy_cut (x : V) (es : List E) (y : V) (S : V -> Prop)
    (h : EP g x es y) (hy : ¬ S y) : ∃ z p1 p2,
      TH g x p1 z S ∧ ¬ S z ∧ EP g z p2 y ∧ es = p1 ++ p2 := by
  classical
  induction es generalizing x with
  | nil =>
      cases valid_epath_nil_inv g x y h
      exact ⟨y, [], [], is_epath_through_vset_nil g y S, hy, valid_epath_empty g y, rfl⟩
  | cons e es ih =>
      rcases valid_epath_cons_inv g x e es y h with ⟨z, hs, hr⟩
      by_cases hz : S z
      · rcases ih z hr with ⟨b, p1, p2, hp1, hb, hp2, heq⟩
        exact ⟨b, e :: p1, p2,
          is_epath_through_vset_cons (g_valid := g_valid) x e z p1 b S hp1 hz hs,
          hb, hp2, by rw [heq]; rfl⟩
      · exact ⟨z, [e], es, is_epath_through_vset_single g x z e S hs, hz, hr, rfl⟩

omit step_aux_unique g_valid in
theorem is_epath_through_vset_app_inv (x : V) (es fs : List E) (y : V) (S : V -> Prop)
    (h : TH g x (es ++ fs) y S) (hes : es ≠ []) (hfs : fs ≠ []) :
    ∃ z, S z ∧ TH g x es z S ∧ TH g z fs y S := by
  rcases valid_epath_app_inv g x es fs y h.1 with ⟨z, hp, hq⟩
  refine ⟨z, h.2 es fs z hes hfs rfl hp, ⟨hp, ?_⟩, ⟨hq, ?_⟩⟩
  · intro q1 q2 b hn1 _ heq hb
    exact h.2 q1 (q2 ++ fs) b hn1
      (fun hn => hfs (List.append_eq_nil_iff.mp hn).2)
      (by rw [heq, List.append_assoc]) hb
  · intro q1 q2 b _ hn2 heq hb
    exact h.2 (es ++ q1) q2 b
      (fun hn => hes (List.append_eq_nil_iff.mp hn).1) hn2
      (by rw [heq, List.append_assoc]) (valid_epath_app g x es z q1 b hp hb)

end Paths

def epath_weight {G : Type u} {E : Type w} [ew : EdgeWeight G E] (g : G) (es : List E) : Option Int :=
  List.foldr Z_op_plus (some 0) (es.map (weight g))

theorem epath_weight_nil {G : Type u} {E : Type w} {g : G} [ew : EdgeWeight G E] :
    epath_weight g ([] : List E) = some 0 := rfl

theorem epath_weight_single {G : Type u} {E : Type w} {g : G} [ew : EdgeWeight G E] (e : E) :
    epath_weight g [e] = weight g e := Z_op_plus_O_r _

theorem epath_weight_cons {G : Type u} {E : Type w} [ew : EdgeWeight G E]
    (g : G) (e : E) (es : List E) :
    epath_weight g (e :: es) = Z_op_plus (weight g e) (epath_weight g es) := rfl

theorem epath_weight_app_assoc {G : Type u} {E : Type w} [ew : EdgeWeight G E]
    (g : G) (es fs : List E) :
    epath_weight g (es ++ fs) = Z_op_plus (epath_weight g es) (epath_weight g fs) := by
  change Zlist_sum ((es ++ fs).map (weight g)) = _
  rw [List.map_append, Zlist_sum_app]
  rfl

section Weights

variable {G : Type u} {V : Type v} {E : Type w}
  [pg : Graph G V E] [gv : GValid G] {P : Type p} [path : Path G V E P]
  {g : G} [ew : EdgeWeight G E]

local notation "EP" => valid_epath (P := P)
local notation "TH" => is_epath_through_vset (P := P)

def min_object_weight_epath (g : G) (x y : V) (es : List E) : Prop :=
  min_object_of_subset Z_op_le (fun es => EP g x es y) (epath_weight g) es

def min_value_weight_epath (g : G) (x y : V) (z : Option Int) : Prop :=
  min_value_of_subset_with_default Z_op_le (fun es => EP g x es y) (epath_weight g) none z

def min_object_weight_epath_in_vset (g : G) (x y : V) (S : V -> Prop) (es : List E) : Prop :=
  min_object_of_subset Z_op_le (fun es => TH g x es y S) (epath_weight g) es

def min_value_weight_epath_in_vset (g : G) (x y : V) (S : V -> Prop) (z : Option Int) : Prop :=
  min_value_of_subset_with_default Z_op_le (fun es => TH g x es y S) (epath_weight g) none z

instance min_value_weight_epath_in_vset_Proper :
    Proper (Eq ==> Eq ==> Eq ==> Sets.equiv ==> Eq ==> Iff)
      (min_value_weight_epath_in_vset (P := P)) where
  proper := by
    intro g1 g2 hg x1 x2 hx y1 y2 hy S1 S2 hS z1 z2 hz
    cases hg; cases hx; cases hy; cases hz
    have hset : S1 = S2 := funext (fun z => propext (hS z))
    cases hset
    rfl

theorem min_value_weight_epath_unique (x y : V) (z1 z2 : Option Int)
    (h1 : min_value_weight_epath (P := P) g x y z1)
    (h2 : min_value_weight_epath (P := P) g x y z2) : z1 = z2 :=
  min_default_unique Z_op_le (epath_weight g) (fun es => EP g x es y) none z1 z2 h1 h2

theorem min_value_weight_epath_in_vset_subset (x y : V) (S1 S2 : V -> Prop) (z1 z2 : Option Int)
    (h1 : min_value_weight_epath_in_vset (P := P) g x y S1 z1) (hsub : Sets.included S1 S2)
    (h2 : min_value_weight_epath_in_vset (P := P) g x y S2 z2) : Z_op_le z2 z1 := by
  rcases h1 with ⟨⟨es, ⟨hp, _⟩, heq⟩, _⟩ | ⟨_, hz1⟩
  · have hp' := is_epath_through_vset_subset g x es y S1 S2 hp hsub
    rcases h2 with ⟨⟨fs, ⟨_, hmin⟩, hfeq⟩, _⟩ | ⟨hall, hz2⟩
    · rw [← heq, ← hfeq]
      exact hmin es hp'
    · rw [hz2, ← heq]
      exact hall es hp'
  · rw [hz1]
    exact Z_op_le_none_r z2

theorem min_value_weight_epath_in_vset_universe (x y : V) (S : V -> Prop) (z1 z2 : Option Int)
    (h1 : min_value_weight_epath (P := P) g x y z1)
    (h2 : min_value_weight_epath_in_vset (P := P) g x y S z2) : Z_op_le z1 z2 := by
  rcases h2 with ⟨⟨es, ⟨hp, _⟩, heq⟩, _⟩ | ⟨_, hz2⟩
  · rcases h1 with ⟨⟨fs, ⟨_, hmin⟩, hfeq⟩, _⟩ | ⟨hall, hz1⟩
    · rw [← heq, ← hfeq]
      exact hmin es hp.1
    · rw [hz1, ← heq]
      exact hall es hp.1
  · rw [hz2]
    exact Z_op_le_none_r z1

theorem min_value_weight_epath_in_vset_determin (x y : V) (S1 S2 : V -> Prop) (z1 z2 : Option Int)
    (h1 : min_value_weight_epath (P := P) g x y z1)
    (hS1 : min_value_weight_epath_in_vset (P := P) g x y S1 z1) (hsub : Sets.included S1 S2)
    (hS2 : min_value_weight_epath_in_vset (P := P) g x y S2 z2) : z1 = z2 :=
  Z_op_le_antisym z1 z2 (min_value_weight_epath_in_vset_universe x y S2 z1 z2 h1 hS2)
    (min_value_weight_epath_in_vset_subset x y S1 S2 z1 z2 hS1 hsub hS2)

end Weights

end GraphLib
