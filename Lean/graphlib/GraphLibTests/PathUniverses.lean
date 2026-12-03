import GraphLib.reachable.path

open GraphLib

universe u v w p r

noncomputable section

variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  {P : Type p} [path : Path G V E P]

-- Exact source-shaped theorem types exclude unused Empty/SinglePath dictionaries.
example : ∀ g a, path_valid g a -> vertex_in_path (P := P) a ≠ [] := path_valid_vertex_not_nil
example [ep : EmptyPath G V E P path] :
    ∀ (_g : G) v, edge_in_path (empty_path v : P) = [] := empty_path_edge
example [cp : ConcatPath G V E P path] :
    ∀ g (a b : P), path_valid g a -> path_valid g b -> tail a = head b ->
      head (concat_path a b) = head a := path_concat_head_elim
example [cp : ConcatPath G V E P path] :
    ∀ g (a b : P), path_valid g a -> path_valid g b -> tail a = head b ->
      tail (concat_path a b) = tail b := path_concat_tail_elim
example [cp : ConcatPath G V E P path] [ext : PathExtensionality G V E P path] :
    ∀ g (a b c : P), path_valid g a -> path_valid g b -> path_valid g c ->
      tail a = head b -> tail b = head c ->
      concat_path (concat_path a b) c = concat_path a (concat_path b c) := path_concat_assoc
example [ep : EmptyPath G V E P path] [cp : ConcatPath G V E P path]
    [ext : PathExtensionality G V E P path] :
    ∀ g (a : P), path_valid g a -> concat_path (empty_path (head a)) a = a := path_concat_id_l
example [ep : EmptyPath G V E P path] [cp : ConcatPath G V E P path]
    [ext : PathExtensionality G V E P path] :
    ∀ g (a : P), path_valid g a -> concat_path a (empty_path (tail a)) = a := path_concat_id_r

variable [ep : EmptyPath G V E P path] [sp : SinglePath G V E P path]
  [cp : ConcatPath G V E P path]

-- Both directions eliminate into arbitrary data universes, not just Prop.
example [d : Destruct1nPath G V E P path ep sp cp] :
    PathInd1n.{u,v,w,p,r} G V E P path ep sp cp := inferInstance
example [d : Destructn1Path G V E P path ep sp cp] :
    PathIndn1.{u,v,w,p,r} G V E P path ep sp cp := inferInstance
example [ind : PathInd1n.{u,v,w,p,max p v w} G V E P path ep sp cp] :
    Destruct1nPath G V E P path ep sp cp := inferInstance
example [ind : PathIndn1.{u,v,w,p,max p v w} G V E P path ep sp cp] :
    Destructn1Path G V E P path ep sp cp := inferInstance
example [ind : PathInd1n.{u,v,w,p,max p v w} G V E P path ep sp cp]
    [ext : PathExtensionality G V E P path] :
    Destructn1Path G V E P path ep sp cp := inferInstance
example [ind : PathIndn1.{u,v,w,p,max p v w} G V E P path ep sp cp]
    [ext : PathExtensionality G V E P path] :
    Destruct1nPath G V E P path ep sp cp := inferInstance

-- Full instance composition also chooses a concrete minimum motive level.
example [d : Destruct1nPath G V E P path ep sp cp]
    [ext : PathExtensionality G V E P path] :
    Destructn1Path G V E P path ep sp cp := inferInstance
example [d : Destructn1Path G V E P path ep sp cp]
    [ext : PathExtensionality G V E P path] :
    Destruct1nPath G V E P path ep sp cp := inferInstance

-- A larger symbolic result universe uses the same public adapters explicitly.
example [ind : PathInd1n.{u,v,w,p,max p v w r} G V E P path ep sp cp] :
    Destruct1nPath G V E P path ep sp cp := PathInd1n2Destruct1nPath.{u,v,w,p,r}
example [ind : PathIndn1.{u,v,w,p,max p v w r} G V E P path ep sp cp] :
    Destructn1Path G V E P path ep sp cp := PathIndn12Destructn1Path.{u,v,w,p,r}
example [ind : PathInd1n.{u,v,w,p,max p v w r} G V E P path ep sp cp]
    [ext : PathExtensionality G V E P path] :
    Destructn1Path G V E P path ep sp cp := PathInd1n2Destructn1Path.{u,v,w,p,r}
example [ind : PathIndn1.{u,v,w,p,max p v w r} G V E P path ep sp cp]
    [ext : PathExtensionality G V E P path] :
    Destruct1nPath G V E P path ep sp cp := PathIndn12Destruct1nPath.{u,v,w,p,r}

example [ind : PathInd1n.{u,v,w,p,max p v w} G V E P path ep sp cp]
    (g : G) (a : P) (h : path_valid g a) : {d : @PathConsView P E V // path_cons_spec g a d} :=
  build_1npath_via_ind1n g a h
example [ind : PathIndn1.{u,v,w,p,max p v w} G V E P path ep sp cp]
    (g : G) (a : P) (h : path_valid g a) : {d : @PathSnocView P E V // path_snoc_spec g a d} :=
  build_n1path_via_indn1 g a h
example [ind : PathInd1n.{u,v,w,p,max p v w} G V E P path ep sp cp]
    [ext : PathExtensionality G V E P path]
    (g : G) (a : P) (h : path_valid g a) : {d : @PathSnocView P E V // path_snoc_spec g a d} :=
  build_n1path_via_ind1n g a h
example [ind : PathIndn1.{u,v,w,p,max p v w} G V E P path ep sp cp]
    [ext : PathExtensionality G V E P path]
    (g : G) (a : P) (h : path_valid g a) : {d : @PathConsView P E V // path_cons_spec g a d} :=
  build_1npath_via_indn1 g a h

example (g : G) (a : P) (z : V) :
    path_cons_spec g a (DestructBase1n z : @PathConsView P E V) ↔ a = empty_path z := Iff.rfl
example (g : G) (a b : P) (x y : V) (e : E) :
    path_cons_spec g a (DestructStep1n b x y e) ↔
      path_valid g b ∧ head b = y ∧ step_aux g e x y ∧ a = concat_path (single_path x y e) b := Iff.rfl
example (g : G) (a : P) (z : V) :
    path_snoc_spec g a (DestructBasen1 z : @PathSnocView P E V) ↔ a = empty_path z := Iff.rfl
example (g : G) (a b : P) (x y : V) (e : E) :
    path_snoc_spec g a (DestructStepn1 b x y e) ↔
      path_valid g b ∧ tail b = x ∧ step_aux g e x y ∧ a = concat_path b (single_path x y e) := Iff.rfl

-- Lean has no Prop-to-Type cumulativity: PLift makes the same motive explicit.
example [ind : PathInd1n.{u,v,w,p,0} G V E P path ep sp cp]
    (g : G) (X : P -> Prop) (h0 : ∀ v, X (empty_path v))
    (hs : ∀ x y e b, step_aux g e x y -> path_valid g b -> head b = y ->
      X b -> X (concat_path (single_path x y e) b)) (a : P) (h : path_valid g a) : X a :=
  (path_ind1n g (fun b => PLift (X b)) (fun v => ⟨h0 v⟩)
    (fun x y e b he hv hh ih => ⟨hs x y e b he hv hh ih.down⟩) a h).down

example [ind : PathIndn1.{u,v,w,p,0} G V E P path ep sp cp]
    (g : G) (X : P -> Prop) (h0 : ∀ v, X (empty_path v))
    (hs : ∀ x y e b, step_aux g e x y -> path_valid g b -> tail b = x ->
      X b -> X (concat_path b (single_path x y e))) (a : P) (h : path_valid g a) : X a :=
  (path_indn1 g (fun b => PLift (X b)) (fun v => ⟨h0 v⟩)
    (fun x y e b he hv hh ih => ⟨hs x y e b he hv hh ih.down⟩) a h).down

-- No source conversion can create induction from no decomposition/induction input.
example : True := by
  fail_if_success
    have _ : Destruct1nPath G V E P path ep sp cp := inferInstance
  trivial

-- A cross-direction conversion requires extensionality; same-direction does not.
example [_ind : PathInd1n.{u,v,w,p,max p v w} G V E P path ep sp cp] : True := by
  fail_if_success
    have _ : Destructn1Path G V E P path ep sp cp := inferInstance
  trivial
example [_ind : PathIndn1.{u,v,w,p,max p v w} G V E P path ep sp cp] : True := by
  fail_if_success
    have _ : Destruct1nPath G V E P path ep sp cp := inferInstance
  trivial

end
