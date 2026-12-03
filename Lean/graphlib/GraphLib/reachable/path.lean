import GraphLib.graph_basic
import GraphLib.Syntax
import GraphLib.Lean.IndexInference
import ListLib.Base.Inductive

namespace GraphLib

universe u v w p r

structure vpath_iff_epath_prop {G : Type u} {V : Type v} {E : Type w}
    [pg : Graph G V E] [gv : GValid G] (g : G) (pv : List V) (pe : List E) : Prop where
  vpath_iff_epath_length : pv.length = pe.length + 1
  vpath_iff_epath_step : ∀ n u v e, 0 ≤ n ∧ n < pe.length ->
    pe[n]? = some e -> pv[n]? = some u -> pv[n + 1]? = some v -> step_aux g e u v

@[graph_infer_index] class Path (G : outParam (Type u)) (V : outParam (Type v)) (E : outParam (Type w))
    [pg : Graph G V E] [gv : GValid G] (P : Type p) where
  path_valid : G -> P -> Prop
  vertex_in_path : P -> List V
  head : P -> V
  head_valid : ∀ g a, path_valid g a -> some (head a) = (vertex_in_path a).head?
  tail : P -> V
  tail_valid : ∀ g a, path_valid g a -> some (tail a) = ListLib.tl_error (vertex_in_path a)
  edge_in_path : P -> List E
  vpath_iff_epath : ∀ g a, path_valid g a ->
    vpath_iff_epath_prop g (vertex_in_path a) (edge_in_path a)

class EmptyPath (G : Type u) (V : Type v) (E : Type w)
    [pg : Graph G V E] [gv : GValid G] (P : Type p) (path : Path G V E P) where
  empty_path : V -> P
  empty_path_valid : ∀ g v, path.path_valid g (empty_path v)
  empty_path_vertex : ∀ v, path.vertex_in_path (empty_path v) = [v]

class SinglePath (G : Type u) (V : Type v) (E : Type w)
    [pg : Graph G V E] [gv : GValid G] (P : Type p) (path : Path G V E P) where
  single_path : V -> V -> E -> P
  single_path_valid : ∀ g u v e, step_aux g e u v -> path.path_valid g (single_path u v e)
  single_path_vertex : ∀ u v e, path.vertex_in_path (single_path u v e) = [u, v]
  single_path_edge : ∀ u v e, path.edge_in_path (single_path u v e) = [e]

class ConcatPath (G : Type u) (V : Type v) (E : Type w)
    [pg : Graph G V E] [gv : GValid G] (P : Type p) (path : Path G V E P) where
  concat_path : P -> P -> P
  concat_path_valid : ∀ g a b, path.path_valid g a -> path.path_valid g b ->
    path.tail a = path.head b -> path.path_valid g (concat_path a b)
  concat_path_vertex : ∀ a b, path.vertex_in_path (concat_path a b) =
    path.vertex_in_path a ++ (path.vertex_in_path b).tail
  concat_path_edge : ∀ a b, path.edge_in_path (concat_path a b) =
    path.edge_in_path a ++ path.edge_in_path b

abbrev vpath_iff_epath_length {G : Type u} {V : Type v} {E : Type w}
    [pg : Graph G V E] [gv : GValid G] (g : G) (pv : List V) (pe : List E) :=
  @vpath_iff_epath_prop.vpath_iff_epath_length G V E pg gv g pv pe

abbrev vpath_iff_epath_step {G : Type u} {V : Type v} {E : Type w}
    [pg : Graph G V E] [gv : GValid G] (g : G) (pv : List V) (pe : List E) :=
  @vpath_iff_epath_prop.vpath_iff_epath_step G V E pg gv g pv pe

export Path (path_valid vertex_in_path head head_valid tail tail_valid edge_in_path vpath_iff_epath)

abbrev empty_path {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [self : EmptyPath G V E P path] :=
  @EmptyPath.empty_path G V E pg gv P path self

abbrev empty_path_valid {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [self : EmptyPath G V E P path] :=
  @EmptyPath.empty_path_valid G V E pg gv P path self

abbrev empty_path_vertex {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [self : EmptyPath G V E P path] :=
  @EmptyPath.empty_path_vertex G V E pg gv P path self
abbrev single_path {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [self : SinglePath G V E P path] :=
  @SinglePath.single_path G V E pg gv P path self

abbrev single_path_valid {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [self : SinglePath G V E P path] :=
  @SinglePath.single_path_valid G V E pg gv P path self

abbrev single_path_vertex {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [self : SinglePath G V E P path] :=
  @SinglePath.single_path_vertex G V E pg gv P path self

abbrev single_path_edge {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [self : SinglePath G V E P path] :=
  @SinglePath.single_path_edge G V E pg gv P path self
abbrev concat_path {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [self : ConcatPath G V E P path] :=
  @ConcatPath.concat_path G V E pg gv P path self

abbrev concat_path_valid {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [self : ConcatPath G V E P path] :=
  @ConcatPath.concat_path_valid G V E pg gv P path self

abbrev concat_path_vertex {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [self : ConcatPath G V E P path] :=
  @ConcatPath.concat_path_vertex G V E pg gv P path self

abbrev concat_path_edge {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [self : ConcatPath G V E P path] :=
  @ConcatPath.concat_path_edge G V E pg gv P path self

inductive PathConsView {P : Type p} {E : Type w} {V : Type v} where
  | DestructBase1n (v : V)
  | DestructStep1n (p : P) (u v : V) (e : E)

inductive PathSnocView {P : Type p} {E : Type w} {V : Type v} where
  | DestructBasen1 (v : V)
  | DestructStepn1 (p : P) (u v : V) (e : E)

export PathConsView (DestructBase1n DestructStep1n)
export PathSnocView (DestructBasen1 DestructStepn1)

def path_cons_spec {G : Type u} {V : Type v} {E : Type w} {P : Type p}
    [pg : Graph G V E] [gv : GValid G] [path : Path G V E P]
    [ep : EmptyPath G V E P path] [sp : SinglePath G V E P path]
    [cp : ConcatPath G V E P path] (g : G) (a : P) (d : @PathConsView P E V) : Prop :=
  match d with
  | .DestructBase1n v => a = empty_path v
  | .DestructStep1n a' u v e =>
      path_valid g a' ∧ head a' = v ∧ step_aux g e u v ∧
        a = concat_path (single_path u v e) a'

def path_snoc_spec {G : Type u} {V : Type v} {E : Type w} {P : Type p}
    [pg : Graph G V E] [gv : GValid G] [path : Path G V E P]
    [ep : EmptyPath G V E P path] [sp : SinglePath G V E P path]
    [cp : ConcatPath G V E P path] (g : G) (a : P) (d : @PathSnocView P E V) : Prop :=
  match d with
  | .DestructBasen1 v => a = empty_path v
  | .DestructStepn1 a' u v e =>
      path_valid g a' ∧ tail a' = u ∧ step_aux g e u v ∧
        a = concat_path a' (single_path u v e)

class Destruct1nPath (G : Type u) (V : Type v) (E : Type w)
    [pg : Graph G V E] [gv : GValid G] (P : Type p) (path : Path G V E P)
    (ep : EmptyPath G V E P path) (sp : SinglePath G V E P path)
    (cp : ConcatPath G V E P path) where
  destruct_1n_path : ∀ g a, path.path_valid g a -> @PathConsView P E V
  destruct_1n_spec : ∀ g a (h : path.path_valid g a),
    @path_cons_spec G V E P pg gv path ep sp cp g a (destruct_1n_path g a h)

class Destructn1Path (G : Type u) (V : Type v) (E : Type w)
    [pg : Graph G V E] [gv : GValid G] (P : Type p) (path : Path G V E P)
    (ep : EmptyPath G V E P path) (sp : SinglePath G V E P path)
    (cp : ConcatPath G V E P path) where
  destruct_n1_path : ∀ g a, path.path_valid g a -> @PathSnocView P E V
  destruct_n1_spec : ∀ g a (h : path.path_valid g a),
    @path_snoc_spec G V E P pg gv path ep sp cp g a (destruct_n1_path g a h)

class PathInd1n (G : Type u) (V : Type v) (E : Type w)
    [pg : Graph G V E] [gv : GValid G] (P : Type p) (path : Path G V E P)
    (ep : EmptyPath G V E P path) (sp : SinglePath G V E P path)
    (cp : ConcatPath G V E P path) where
  path_ind1n : ∀ g (X : P -> Type r), (∀ v, X (ep.empty_path v)) ->
    (∀ u v e a, step_aux g e u v -> path.path_valid g a -> path.head a = v ->
      X a -> X (cp.concat_path (sp.single_path u v e) a)) ->
    ∀ a, path.path_valid g a -> X a

class PathIndn1 (G : Type u) (V : Type v) (E : Type w)
    [pg : Graph G V E] [gv : GValid G] (P : Type p) (path : Path G V E P)
    (ep : EmptyPath G V E P path) (sp : SinglePath G V E P path)
    (cp : ConcatPath G V E P path) where
  path_indn1 : ∀ g (X : P -> Type r), (∀ v, X (ep.empty_path v)) ->
    (∀ u v e a, step_aux g e u v -> path.path_valid g a -> path.tail a = u ->
      X a -> X (cp.concat_path a (sp.single_path u v e))) ->
    ∀ a, path.path_valid g a -> X a

class PathExtensionality (G : Type u) (V : Type v) (E : Type w)
    [pg : Graph G V E] [gv : GValid G] (P : Type p) (path : Path G V E P) : Prop where
  path_ext : ∀ g a b, path.path_valid g a -> path.path_valid g b ->
    path.head a = path.head b -> path.edge_in_path a = path.edge_in_path b -> a = b

abbrev destruct_1n_path {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [ep : EmptyPath G V E P path] [sp : SinglePath G V E P path] [cp : ConcatPath G V E P path]
    [self : Destruct1nPath G V E P path ep sp cp] :=
  @Destruct1nPath.destruct_1n_path G V E pg gv P path ep sp cp self

abbrev destruct_1n_spec {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [ep : EmptyPath G V E P path] [sp : SinglePath G V E P path] [cp : ConcatPath G V E P path]
    [self : Destruct1nPath G V E P path ep sp cp] :=
  @Destruct1nPath.destruct_1n_spec G V E pg gv P path ep sp cp self
abbrev destruct_n1_path {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [ep : EmptyPath G V E P path] [sp : SinglePath G V E P path] [cp : ConcatPath G V E P path]
    [self : Destructn1Path G V E P path ep sp cp] :=
  @Destructn1Path.destruct_n1_path G V E pg gv P path ep sp cp self

abbrev destruct_n1_spec {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [ep : EmptyPath G V E P path] [sp : SinglePath G V E P path] [cp : ConcatPath G V E P path]
    [self : Destructn1Path G V E P path ep sp cp] :=
  @Destructn1Path.destruct_n1_spec G V E pg gv P path ep sp cp self
abbrev path_ind1n {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [ep : EmptyPath G V E P path] [sp : SinglePath G V E P path] [cp : ConcatPath G V E P path]
    [self : PathInd1n.{u,v,w,p,r} G V E P path ep sp cp] :=
  @PathInd1n.path_ind1n G V E pg gv P path ep sp cp self
abbrev path_indn1 {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [ep : EmptyPath G V E P path] [sp : SinglePath G V E P path] [cp : ConcatPath G V E P path]
    [self : PathIndn1.{u,v,w,p,r} G V E P path ep sp cp] :=
  @PathIndn1.path_indn1 G V E pg gv P path ep sp cp self
abbrev path_ext {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] {P : Type p} [path : Path G V E P]
    [self : PathExtensionality G V E P path] :=
  @PathExtensionality.path_ext G V E pg gv P path self

theorem Some_inversion {A : Type u} (x y : A) (h : some x = some y) : x = y := Option.some.inj h
theorem Some_injection {A : Type u} (x y : A) (h : x = y) : some x = some y := congrArg some h

section Derivation

variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  {P : Type p} [path : Path G V E P]

theorem path_valid_vertex_not_nil (g : G) (a : P) (h : path_valid g a) :
    vertex_in_path a ≠ [] := by
  have hl := (vpath_iff_epath g a h).vpath_iff_epath_length
  intro heq
  rw [heq] at hl
  simp only [List.length_nil] at hl
  omega

variable [ep : EmptyPath G V E P path]

theorem empty_path_edge (g : G) (v : V) : edge_in_path (empty_path v : P) = [] := by
  have hl := (vpath_iff_epath g (empty_path v : P) (empty_path_valid g v)).vpath_iff_epath_length
  rw [empty_path_vertex] at hl
  apply List.length_eq_zero_iff.mp
  simp only [List.length_cons, List.length_nil] at hl
  omega

private theorem empty_head (g : G) (v : V) : head (empty_path v : P) = v := by
  have h := head_valid g (empty_path v : P) (empty_path_valid g v)
  rw [empty_path_vertex] at h
  exact Option.some.inj h

private theorem empty_tail (g : G) (v : V) : tail (empty_path v : P) = v := by
  have h := tail_valid g (empty_path v : P) (empty_path_valid g v)
  rw [empty_path_vertex] at h
  exact Option.some.inj h

variable [sp : SinglePath G V E P path] [cp : ConcatPath G V E P path]

@[instance] noncomputable opaque Destruct1n2PathInd1n
    [d : Destruct1nPath G V E P path ep sp cp] : PathInd1n.{u,v,w,p,r} G V E P path ep sp cp := by
  constructor
  intro g X hbase hstep a ha
  let f : ∀ n, ∀ a : P, path_valid g a -> (edge_in_path a).length = n -> X a :=
    fun n => Nat.strongRecOn n fun n ih a ha hn => by
      have hs := destruct_1n_spec g a ha
      change path_cons_spec g a (destruct_1n_path g a ha) at hs
      cases hd : destruct_1n_path g a ha with
      | DestructBase1n v =>
          rw [hd] at hs
          change a = empty_path v at hs
          subst a
          exact hbase v
      | DestructStep1n b u v e =>
          rw [hd] at hs
          change path_valid g b ∧ head b = v ∧ step_aux g e u v ∧
            a = concat_path (single_path u v e) b at hs
          have heq := hs.2.2.2
          have hlt : (edge_in_path b).length < n := by
            rw [heq, concat_path_edge, single_path_edge, List.length_append] at hn
            simp only [List.length_cons, List.length_nil] at hn
            omega
          exact heq.symm ▸ hstep u v e b hs.2.2.1 hs.1 hs.2.1
            (ih _ hlt b hs.1 rfl)
  exact f _ a ha rfl

@[instance] noncomputable opaque Destructn12PathIndn1
    [d : Destructn1Path G V E P path ep sp cp] : PathIndn1.{u,v,w,p,r} G V E P path ep sp cp := by
  constructor
  intro g X hbase hstep a ha
  let f : ∀ n, ∀ a : P, path_valid g a -> (edge_in_path a).length = n -> X a :=
    fun n => Nat.strongRecOn n fun n ih a ha hn => by
      have hs := destruct_n1_spec g a ha
      change path_snoc_spec g a (destruct_n1_path g a ha) at hs
      cases hd : destruct_n1_path g a ha with
      | DestructBasen1 v =>
          rw [hd] at hs
          change a = empty_path v at hs
          subst a
          exact hbase v
      | DestructStepn1 b u v e =>
          rw [hd] at hs
          change path_valid g b ∧ tail b = u ∧ step_aux g e u v ∧
            a = concat_path b (single_path u v e) at hs
          have heq := hs.2.2.2
          have hlt : (edge_in_path b).length < n := by
            rw [heq, concat_path_edge, single_path_edge, List.length_append] at hn
            simp only [List.length_cons, List.length_nil] at hn
            omega
          exact heq.symm ▸ hstep u v e b hs.2.2.1 hs.1 hs.2.1
            (ih _ hlt b hs.1 rfl)
  exact f _ a ha rfl

def build_1npath_via_ind1n [ind : PathInd1n.{u,v,w,p,max p v w r} G V E P path ep sp cp]
    (g : G) (a : P) (h : path_valid g a) : {d : @PathConsView P E V // path_cons_spec g a d} :=
  (path_ind1n g (fun a => ULift.{r} {d : @PathConsView P E V // path_cons_spec g a d})
    (fun v => ⟨⟨.DestructBase1n v, rfl⟩⟩)
    (fun u v e a hs hv hh _ => ⟨⟨.DestructStep1n a u v e, hv, hh, hs, rfl⟩⟩) a h).down

@[instance] noncomputable opaque PathInd1n2Destruct1nPath
    [ind : PathInd1n.{u,v,w,p,max p v w r} G V E P path ep sp cp] :
    Destruct1nPath G V E P path ep sp cp := {
  destruct_1n_path g a h := (build_1npath_via_ind1n.{u,v,w,p,r} g a h).val
  destruct_1n_spec g a h := (build_1npath_via_ind1n.{u,v,w,p,r} g a h).property }

def build_n1path_via_indn1 [ind : PathIndn1.{u,v,w,p,max p v w r} G V E P path ep sp cp]
    (g : G) (a : P) (h : path_valid g a) : {d : @PathSnocView P E V // path_snoc_spec g a d} :=
  (path_indn1 g (fun a => ULift.{r} {d : @PathSnocView P E V // path_snoc_spec g a d})
    (fun v => ⟨⟨.DestructBasen1 v, rfl⟩⟩)
    (fun u v e a hs hv ht _ => ⟨⟨.DestructStepn1 a u v e, hv, ht, hs, rfl⟩⟩) a h).down

@[instance] noncomputable opaque PathIndn12Destructn1Path
    [ind : PathIndn1.{u,v,w,p,max p v w r} G V E P path ep sp cp] :
    Destructn1Path G V E P path ep sp cp := {
  destruct_n1_path g a h := (build_n1path_via_indn1.{u,v,w,p,r} g a h).val
  destruct_n1_spec g a h := (build_n1path_via_indn1.{u,v,w,p,r} g a h).property }

omit ep sp in
theorem path_concat_head_elim (g : G) (a b : P) (ha : path_valid g a) (hb : path_valid g b)
    (hab : tail a = head b) : head (concat_path a b) = head a := by
  apply Option.some.inj
  rw [head_valid g _ (concat_path_valid g a b ha hb hab), head_valid g a ha, concat_path_vertex]
  cases hv : vertex_in_path a with
  | nil => exact (path_valid_vertex_not_nil g a ha hv).elim
  | cons x xs => rfl

omit ep sp in
theorem path_concat_tail_elim (g : G) (a b : P) (ha : path_valid g a) (hb : path_valid g b)
    (hab : tail a = head b) : tail (concat_path a b) = tail b := by
  apply Option.some.inj
  rw [tail_valid g _ (concat_path_valid g a b ha hb hab), tail_valid g b hb, concat_path_vertex]
  have hh : ListLib.tl_error (vertex_in_path a) = (vertex_in_path b).head? := by
    rw [← tail_valid g a ha, ← head_valid g b hb, hab]
  simpa only [ListLib.skipn, AUXLib.skipn, List.drop_one] using
    ListLib.tl_error_app_skipn_connected (vertex_in_path a) (vertex_in_path b)
      (path_valid_vertex_not_nil g a ha) (path_valid_vertex_not_nil g b hb) hh

omit ep sp in
theorem path_concat_assoc [ext : PathExtensionality G V E P path]
    (g : G) (a b c : P) (ha : path_valid g a) (hb : path_valid g b) (hc : path_valid g c)
    (hab : tail a = head b) (hbc : tail b = head c) :
    concat_path (concat_path a b) c = concat_path a (concat_path b c) := by
  have habv := concat_path_valid g a b ha hb hab
  have hbcv := concat_path_valid g b c hb hc hbc
  have hl : tail (concat_path a b) = head c := (path_concat_tail_elim g a b ha hb hab).trans hbc
  have hr : tail a = head (concat_path b c) := hab.trans (path_concat_head_elim g b c hb hc hbc).symm
  apply path_ext g _ _ (concat_path_valid g _ c habv hc hl) (concat_path_valid g a _ ha hbcv hr)
  · rw [path_concat_head_elim g _ c habv hc hl, path_concat_head_elim g a b ha hb hab,
      path_concat_head_elim g a _ ha hbcv hr]
  · simp only [concat_path_edge, List.append_assoc]

omit sp in
theorem path_concat_id_l [ext : PathExtensionality G V E P path]
    (g : G) (a : P) (ha : path_valid g a) : concat_path (empty_path (head a)) a = a := by
  have hv := empty_path_valid g (head a) (P := P)
  have hh := empty_tail g (head a) (P := P)
  apply path_ext g _ a (concat_path_valid g _ a hv ha hh) ha
  · rw [path_concat_head_elim g _ a hv ha hh, empty_head g]
  · rw [concat_path_edge, empty_path_edge g, List.nil_append]

omit sp in
theorem path_concat_id_r [ext : PathExtensionality G V E P path]
    (g : G) (a : P) (ha : path_valid g a) : concat_path a (empty_path (tail a)) = a := by
  have hv := empty_path_valid g (tail a) (P := P)
  have hh := (empty_head g (tail a) (P := P)).symm
  apply path_ext g _ a (concat_path_valid g a _ ha hv hh) ha
  · exact path_concat_head_elim g a _ ha hv hh
  · rw [concat_path_edge, empty_path_edge g, List.append_nil]

omit ep cp in
private theorem single_head (g : G) (u v : V) (e : E) (hs : step_aux g e u v) :
    head (single_path u v e : P) = u := by
  have hh := head_valid g (single_path u v e : P) (single_path_valid g u v e hs)
  rw [single_path_vertex] at hh
  exact Option.some.inj hh

omit ep cp in
private theorem single_tail (g : G) (u v : V) (e : E) (hs : step_aux g e u v) :
    tail (single_path u v e : P) = v := by
  have ht := tail_valid g (single_path u v e : P) (single_path_valid g u v e hs)
  rw [single_path_vertex] at ht
  exact Option.some.inj ht

def build_n1path_via_ind1n (g : G) (a : P) (h : path_valid g a)
    [ind : PathInd1n.{u,v,w,p,max p v w r} G V E P path ep sp cp]
    [ext : PathExtensionality G V E P path] :
    {d : @PathSnocView P E V // path_snoc_spec g a d} :=
  (path_ind1n g (fun a => ULift.{r} {d : @PathSnocView P E V // path_snoc_spec g a d})
    (fun v => ⟨⟨.DestructBasen1 v, rfl⟩⟩)
    (fun u v e b hs hb hh ih => by
      have hsv := single_path_valid g u v e hs (P := P)
      have hsh := single_head g u v e hs (P := P)
      have hst := single_tail g u v e hs (P := P)
      rcases ih with ⟨⟨view, hview⟩⟩
      cases view with
      | DestructBasen1 z =>
          change b = empty_path z at hview
          subst b
          have hz := (empty_head g z (P := P)).symm.trans hh
          subst z
          refine ⟨⟨.DestructStepn1 (empty_path u) u v e,
            empty_path_valid g u, empty_tail g u, hs, ?_⟩⟩
          calc
            concat_path (single_path u v e) (empty_path v) = (single_path u v e : P) := by
              simpa only [hst] using path_concat_id_r g _ hsv
            _ = concat_path (empty_path u) (single_path u v e) := by
              symm
              simpa only [hsh] using path_concat_id_l g _ hsv
      | DestructStepn1 pre u' v' e' =>
          change path_valid g pre ∧ tail pre = u' ∧ step_aux g e' u' v' ∧
            b = concat_path pre (single_path u' v' e') at hview
          have hpv := hview.1
          have hpt := hview.2.1
          have hps := hview.2.2.1
          have heq := hview.2.2.2
          have hlast := single_path_valid g u' v' e' hps (P := P)
          have hconn := hpt.trans (single_head g u' v' e' hps (P := P)).symm
          have hphead : v = head pre := hh.symm.trans (by
            rw [heq]
            exact path_concat_head_elim g _ _ hpv hlast hconn)
          have hconn' := hst.trans hphead
          refine ⟨⟨.DestructStepn1 (concat_path (single_path u v e) pre) u' v' e',
            concat_path_valid g _ _ hsv hpv hconn',
            (path_concat_tail_elim g _ _ hsv hpv hconn').trans hpt, hps, ?_⟩⟩
          rw [heq]
          exact (path_concat_assoc g _ _ _ hsv hpv hlast hconn' hconn).symm) a h).down

@[instance] noncomputable opaque PathInd1n2Destructn1Path
    [ind : PathInd1n.{u,v,w,p,max p v w r} G V E P path ep sp cp]
    [ext : PathExtensionality G V E P path] : Destructn1Path G V E P path ep sp cp := {
  destruct_n1_path g a h := (build_n1path_via_ind1n.{u,v,w,p,r} g a h).val
  destruct_n1_spec g a h := (build_n1path_via_ind1n.{u,v,w,p,r} g a h).property }

def build_1npath_via_indn1 (g : G) (a : P) (h : path_valid g a)
    [ind : PathIndn1.{u,v,w,p,max p v w r} G V E P path ep sp cp]
    [ext : PathExtensionality G V E P path] :
    {d : @PathConsView P E V // path_cons_spec g a d} :=
  (path_indn1 g (fun a => ULift.{r} {d : @PathConsView P E V // path_cons_spec g a d})
    (fun v => ⟨⟨.DestructBase1n v, rfl⟩⟩)
    (fun u v e b hs hb ht ih => by
      have hsv := single_path_valid g u v e hs (P := P)
      have hsh := single_head g u v e hs (P := P)
      have hst := single_tail g u v e hs (P := P)
      rcases ih with ⟨⟨view, hview⟩⟩
      cases view with
      | DestructBase1n z =>
          change b = empty_path z at hview
          subst b
          have hz := (empty_tail g z (P := P)).symm.trans ht
          subst z
          refine ⟨⟨.DestructStep1n (empty_path v) u v e,
            empty_path_valid g v, empty_head g v, hs, ?_⟩⟩
          calc
            concat_path (empty_path u) (single_path u v e) = (single_path u v e : P) := by
              simpa only [hsh] using path_concat_id_l g _ hsv
            _ = concat_path (single_path u v e) (empty_path v) := by
              symm
              simpa only [hst] using path_concat_id_r g _ hsv
      | DestructStep1n rest u' v' e' =>
          change path_valid g rest ∧ head rest = v' ∧ step_aux g e' u' v' ∧
            b = concat_path (single_path u' v' e') rest at hview
          have hrv := hview.1
          have hrh := hview.2.1
          have hrs := hview.2.2.1
          have heq := hview.2.2.2
          have hfirst := single_path_valid g u' v' e' hrs (P := P)
          have hconn := (single_tail g u' v' e' hrs (P := P)).trans hrh.symm
          have hrt : tail rest = u := (path_concat_tail_elim g _ _ hfirst hrv hconn).symm.trans (by
            rw [← heq]
            exact ht)
          have hconn' := hrt.trans hsh.symm
          refine ⟨⟨.DestructStep1n (concat_path rest (single_path u v e)) u' v' e',
            concat_path_valid g _ _ hrv hsv hconn',
            (path_concat_head_elim g _ _ hrv hsv hconn').trans hrh, hrs, ?_⟩⟩
          rw [heq]
          exact path_concat_assoc g _ _ _ hfirst hrv hsv hconn hconn') a h).down

@[instance] noncomputable opaque PathIndn12Destruct1nPath
    [ind : PathIndn1.{u,v,w,p,max p v w r} G V E P path ep sp cp]
    [ext : PathExtensionality G V E P path] : Destruct1nPath G V E P path ep sp cp := {
  destruct_1n_path g a h := (build_1npath_via_indn1.{u,v,w,p,r} g a h).val
  destruct_1n_spec g a h := (build_1npath_via_indn1.{u,v,w,p,r} g a h).property }

-- Prefer the view's minimum motive universe when search composes conversions.
-- Otherwise Destruct -> Ind -> Destruct can leave the extra level unconstrained.
-- At default priority, later client instances still take precedence.
private noncomputable instance (priority := 1000) canonicalInd1nDestruct1n
    [ind : PathInd1n.{u,v,w,p,max p v w} G V E P path ep sp cp] :
    Destruct1nPath G V E P path ep sp cp := PathInd1n2Destruct1nPath.{u,v,w,p,0}

private noncomputable instance (priority := 1000) canonicalIndn1Destructn1
    [ind : PathIndn1.{u,v,w,p,max p v w} G V E P path ep sp cp] :
    Destructn1Path G V E P path ep sp cp := PathIndn12Destructn1Path.{u,v,w,p,0}

private noncomputable instance (priority := 1000) canonicalInd1nDestructn1
    [ind : PathInd1n.{u,v,w,p,max p v w} G V E P path ep sp cp]
    [ext : PathExtensionality G V E P path] :
    Destructn1Path G V E P path ep sp cp := PathInd1n2Destructn1Path.{u,v,w,p,0}

private noncomputable instance (priority := 1000) canonicalIndn1Destruct1n
    [ind : PathIndn1.{u,v,w,p,max p v w} G V E P path ep sp cp]
    [ext : PathExtensionality G V E P path] :
    Destruct1nPath G V E P path ep sp cp := PathIndn12Destruct1nPath.{u,v,w,p,0}

end Derivation

@[match_pattern] abbrev Build_vpath_iff_epath_prop
    (G : Type u) (V : Type v) (E : Type w) (pg : Graph G V E) (gv : GValid G)
    (g : G) (pv : List V) (pe : List E) := @vpath_iff_epath_prop.mk G V E pg gv g pv pe

@[match_pattern] abbrev Build_Path (G : Type u) (V : Type v) (E : Type w)
    (pg : Graph G V E) (gv : GValid G) (P : Type p) := @Path.mk G V E pg gv P

@[match_pattern] abbrev Build_EmptyPath (G : Type u) (V : Type v) (E : Type w)
    (pg : Graph G V E) (gv : GValid G) (P : Type p) (path : Path G V E P) :=
  @EmptyPath.mk G V E pg gv P path

@[match_pattern] abbrev Build_SinglePath (G : Type u) (V : Type v) (E : Type w)
    (pg : Graph G V E) (gv : GValid G) (P : Type p) (path : Path G V E P) :=
  @SinglePath.mk G V E pg gv P path

@[match_pattern] abbrev Build_ConcatPath (G : Type u) (V : Type v) (E : Type w)
    (pg : Graph G V E) (gv : GValid G) (P : Type p) (path : Path G V E P) :=
  @ConcatPath.mk G V E pg gv P path

@[match_pattern] abbrev Build_Destruct1nPath (G : Type u) (V : Type v) (E : Type w)
    (pg : Graph G V E) (gv : GValid G) (P : Type p) (path : Path G V E P)
    (ep : EmptyPath G V E P path) (sp : SinglePath G V E P path) (cp : ConcatPath G V E P path) :=
  @Destruct1nPath.mk G V E pg gv P path ep sp cp

@[match_pattern] abbrev Build_Destructn1Path (G : Type u) (V : Type v) (E : Type w)
    (pg : Graph G V E) (gv : GValid G) (P : Type p) (path : Path G V E P)
    (ep : EmptyPath G V E P path) (sp : SinglePath G V E P path) (cp : ConcatPath G V E P path) :=
  @Destructn1Path.mk G V E pg gv P path ep sp cp

@[match_pattern] abbrev Build_PathInd1n (G : Type u) (V : Type v) (E : Type w)
    (pg : Graph G V E) (gv : GValid G) (P : Type p) (path : Path G V E P)
    (ep : EmptyPath G V E P path) (sp : SinglePath G V E P path) (cp : ConcatPath G V E P path) :=
  @PathInd1n.mk G V E pg gv P path ep sp cp

@[match_pattern] abbrev Build_PathIndn1 (G : Type u) (V : Type v) (E : Type w)
    (pg : Graph G V E) (gv : GValid G) (P : Type p) (path : Path G V E P)
    (ep : EmptyPath G V E P path) (sp : SinglePath G V E P path) (cp : ConcatPath G V E P path) :=
  @PathIndn1.mk G V E pg gv P path ep sp cp

@[match_pattern] abbrev Build_PathExtensionality (G : Type u) (V : Type v) (E : Type w)
    (pg : Graph G V E) (gv : GValid G) (P : Type p) (path : Path G V E P) :=
  @PathExtensionality.mk G V E pg gv P path

end GraphLib
