import GraphLib.reachable.path

open GraphLib

universe u v w p r

noncomputable section

variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  {P : Type p} [path : Path G V E P]
  [ep : EmptyPath G V E P path] [sp : SinglePath G V E P path] [cp : ConcatPath G V E P path]

example (h : @Path G V E pg gv P) : @Path G V E pg gv P :=
  match h with
  | Build_Path _ _ _ _ _ _ valid vertices first hf last hl edges he =>
      Build_Path G V E pg gv P valid vertices first hf last hl edges he

example (h : @EmptyPath G V E pg gv P path) : @EmptyPath G V E pg gv P path :=
  match h with
  | Build_EmptyPath _ _ _ _ _ _ _ empty valid vertices =>
      Build_EmptyPath G V E pg gv P path empty valid vertices

example (h : @SinglePath G V E pg gv P path) : @SinglePath G V E pg gv P path :=
  match h with
  | Build_SinglePath _ _ _ _ _ _ _ single valid vertices edges =>
      Build_SinglePath G V E pg gv P path single valid vertices edges

example (h : @ConcatPath G V E pg gv P path) : @ConcatPath G V E pg gv P path :=
  match h with
  | Build_ConcatPath _ _ _ _ _ _ _ concat valid vertices edges =>
      Build_ConcatPath G V E pg gv P path concat valid vertices edges

example (h : @Destruct1nPath G V E pg gv P path ep sp cp) : @Destruct1nPath G V E pg gv P path ep sp cp :=
  match h with
  | Build_Destruct1nPath _ _ _ _ _ _ _ _ _ _ view spec =>
      Build_Destruct1nPath G V E pg gv P path ep sp cp view spec

example (h : @Destructn1Path G V E pg gv P path ep sp cp) : @Destructn1Path G V E pg gv P path ep sp cp :=
  match h with
  | Build_Destructn1Path _ _ _ _ _ _ _ _ _ _ view spec =>
      Build_Destructn1Path G V E pg gv P path ep sp cp view spec

example (h : @PathInd1n.{u,v,w,p,r} G V E pg gv P path ep sp cp) : @PathInd1n.{u,v,w,p,r} G V E pg gv P path ep sp cp :=
  match h with
  | Build_PathInd1n _ _ _ _ _ _ _ _ _ _ ind =>
      Build_PathInd1n G V E pg gv P path ep sp cp ind

example (h : @PathIndn1.{u,v,w,p,r} G V E pg gv P path ep sp cp) : @PathIndn1.{u,v,w,p,r} G V E pg gv P path ep sp cp :=
  match h with
  | Build_PathIndn1 _ _ _ _ _ _ _ _ _ _ ind =>
      Build_PathIndn1 G V E pg gv P path ep sp cp ind

example (h : @PathExtensionality G V E pg gv P path) : @PathExtensionality G V E pg gv P path :=
  match h with
  | Build_PathExtensionality _ _ _ _ _ _ _ ext =>
      Build_PathExtensionality G V E pg gv P path ext

example (g : G) (pv : List V) (pe : List E) (h : vpath_iff_epath_prop g pv pe) :
    vpath_iff_epath_prop g pv pe :=
  match h with
  | Build_vpath_iff_epath_prop _ _ _ _ _ _ _ _ len steps =>
      Build_vpath_iff_epath_prop G V E pg gv g pv pe len steps

example (g : G) (pv : List V) (pe : List E) (h : vpath_iff_epath_prop g pv pe) :
    pv.length = pe.length + 1 := vpath_iff_epath_length g pv pe h

example (g : G) (pv : List V) (pe : List E) :
    vpath_iff_epath_prop g pv pe -> pv.length = pe.length + 1 :=
  vpath_iff_epath_length g pv pe

example (g : G) (pv : List V) (pe : List E) (h : vpath_iff_epath_prop g pv pe) :
    pv.length = pe.length + 1 := h.vpath_iff_epath_length

example (g : G) (pv : List V) (pe : List E) (h : vpath_iff_epath_prop g pv pe)
    (n : Nat) (x y : V) (e : E) (hn : 0 ≤ n ∧ n < pe.length)
    (he : pe[n]? = some e) (hx : pv[n]? = some x) (hy : pv[n + 1]? = some y) :
    step_aux g e x y := vpath_iff_epath_step g pv pe h n x y e hn he hx hy

example (g : G) (pv : List V) (pe : List E) (h : vpath_iff_epath_prop g pv pe) :
    ∀ n x y e, 0 ≤ n ∧ n < pe.length -> pe[n]? = some e ->
      pv[n]? = some x -> pv[n + 1]? = some y -> step_aux g e x y :=
  vpath_iff_epath_step g pv pe h

example (g : G) (pv : List V) (pe : List E) (h : vpath_iff_epath_prop g pv pe)
    (n : Nat) (x y : V) (e : E) (hn : 0 ≤ n ∧ n < pe.length)
    (he : pe[n]? = some e) (hx : pv[n]? = some x) (hy : pv[n + 1]? = some y) :
    step_aux g e x y := h.vpath_iff_epath_step n x y e hn he hx hy

example (g : G) (a : P) (h : path_valid g a) :
    some (head a) = (vertex_in_path a).head? := head_valid g a h
example (g : G) (a : P) (h : path_valid g a) :
    some (tail a) = ListLib.tl_error (vertex_in_path a) := tail_valid g a h
example (g : G) (a : P) (h : path_valid g a) :
    vpath_iff_epath_prop g (vertex_in_path a) (edge_in_path a) := vpath_iff_epath g a h

example (d : @PathConsView P E V) : @PathConsView P E V :=
  match d with
  | DestructBase1n v => DestructBase1n v
  | DestructStep1n a u v e => DestructStep1n a u v e
example (d : @PathSnocView P E V) : @PathSnocView P E V := by
  cases d with
  | DestructBasen1 v => exact DestructBasen1 v
  | DestructStepn1 a u v e => exact DestructStepn1 a u v e

example [ind : PathInd1n.{u,v,w,p,r} G V E P path ep sp cp]
    (g : G) (X : P -> Type r) (h0 : ∀ v, X (empty_path v))
    (hs : ∀ x y e b, step_aux g e x y -> path_valid g b -> head b = y ->
      X b -> X (concat_path (single_path x y e) b)) (a : P) (h : path_valid g a) : X a :=
  path_ind1n g X h0 hs a h

example [ind : PathIndn1.{u,v,w,p,r} G V E P path ep sp cp]
    (g : G) (X : P -> Type r) (h0 : ∀ v, X (empty_path v))
    (hs : ∀ x y e b, step_aux g e x y -> path_valid g b -> tail b = x ->
      X b -> X (concat_path b (single_path x y e))) (a : P) (h : path_valid g a) : X a :=
  path_indn1 g X h0 hs a h

-- Two graph interpretations may share P; selecting the source dictionary is explicit.
example {G' : Type r} [pg' : Graph G' V E] [gv' : GValid G']
    [_other : @Path G' V E pg' gv' P] (a : P) : V :=
  head (pg := pg) (gv := gv) (self := path) a

end
