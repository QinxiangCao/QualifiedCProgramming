import GraphLib.reachable.vpath
import GraphLib.reachable.epath

open GraphLib AUXLib MaxMinLib

universe u v w p a b

section IndependentCarriers

variable {G : Type u} {V : Type v} {E : Type w} {P : Type p}
  [pg : Graph G V E] [gv : GValid G] [path : Path G V E P]
  [ep : EmptyPath G V E P path] [sp : SinglePath G V E P path]
  [cp : ConcatPath G V E P path] [d : Destruct1nPath G V E P path ep sp cp]
  [ew : EdgeWeight G E]

example := @is_path G V E P pg gv path
example := @is_empty_path G V E P pg gv path ep
example := @interior V
example := @is_path_through_vset G V E P pg gv path
example := @is_simple_path G V E P pg gv path

example := @valid_vpath G V E pg gv P path
example := @valid_vpath_empty G V E pg gv P path ep
example := @single_vpath_valid G V E pg gv P path sp
example := @valid_vpath_app G V E pg gv P path cp
example := @valid_vpath_ind_1n G V E pg gv P path ep sp cp d
example := @valid_vpath_ind_n1 G V E pg gv P path ep sp cp d
example := @reachable_valid_vpath G V E pg gv P path ep sp cp d
example := @valid_vpath_simple G V E pg gv P path ep sp cp d
example := @is_vpath_through_exactly_vset_correct G V E pg gv P path ep sp cp d

example := @valid_epath G V E pg gv P path
example := @valid_epath_empty G V E pg gv P path ep
example := @valid_epath_single G V E pg gv P path sp
example := @valid_epath_app G V E pg gv P path cp
example := @valid_epath_ind_1n G V E pg gv P path ep sp cp d
example := @valid_epath_ind_n1 G V E pg gv P path ep sp cp d
example := @reachable_valid_epath G V E pg gv P path ep sp cp
example := @reachable_without_valid_epath G V E pg gv P path ep sp cp
example := @valid_epath_shorten_cycle G V E pg gv P path ep sp cp d
example := @valid_epath_simple_Forall G V E pg gv P path ep sp cp d
example := @is_epath_through_vset_app_inv G V E pg gv P path ep sp cp d

example := @path_weight G V E P pg gv ew path
example := @min_weight_path G V E P pg gv ew path
example := @min_weight_distance G V E P pg gv ew path
example := @min_weight_path_in_vset G V E P pg gv ew path
example := @min_weight_distance_in_vset G V E P pg gv ew path
example := @epath_weight G E ew
example := @min_object_weight_epath G V E pg gv P path ew
example := @min_value_weight_epath G V E pg gv P path ew
example := @min_object_weight_epath_in_vset G V E pg gv P path ew
example := @min_value_weight_epath_in_vset G V E pg gv P path ew
example := @min_value_weight_epath_unique G V E pg gv P path
example := @min_value_weight_epath_in_vset_subset G V E pg gv P path
example := @min_value_weight_epath_in_vset_determin G V E pg gv P path

example : Proper (Eq ==> Eq ==> Eq ==> Eq ==> Sets.equiv ==> Iff)
    (is_epath_through_vset (P := P) (pg := pg)) := inferInstance
example : Proper (Eq ==> Eq ==> Eq ==> Sets.equiv ==> Eq ==> Iff)
    (min_value_weight_epath_in_vset (P := P) (pg := pg) (ew := ew)) := inferInstance

variable [su : StepUniqueDirected G V E] {g : G} (hg : gvalid g)

example := @step_aux_unique_end G V E pg gv su g hg
example := @step_aux_unique_start G V E pg gv su g hg
example := @valid_epath_unique_end G V E pg gv P path ep sp cp d su g hg
example := @valid_epath_unique_start G V E pg gv P path ep sp cp d su g hg
example := @is_epath_through_vset_app G V E pg gv P path ep sp cp d su g hg
example := @is_epath_through_vset_union G V E pg gv P path ep sp cp d su g hg
example := @is_epath_through_vset_split G V E pg gv P path ep sp cp d su g hg
example := @is_epath_through_vset_greedy_cut G V E pg gv P path ep sp cp d su g hg

end IndependentCarriers

section MinimalDependencies

variable {G : Type u} {V : Type v} {E : Type w} {P : Type p}
  [pg : Graph G V E] [gv : GValid G] [path : Path G V E P]

example (g : G) (x y : V) (vs : List V) :
    valid_vpath (P := P) g x vs y ↔
      ∃ q : P, path_valid g q ∧ vertex_in_path q = vs ∧ head q = x ∧ tail q = y := Iff.rfl
example (g : G) (x y : V) (es : List E) :
    valid_epath (P := P) g x es y ↔
      ∃ q : P, path_valid g q ∧ edge_in_path q = es ∧ head q = x ∧ tail q = y := Iff.rfl
example (g : G) (x y : V) (es : List E) (S : V -> Prop) :
    is_epath_through_vset (P := P) g x es y S ↔
      valid_epath (P := P) g x es y ∧ ∀ p1 p2 z, p1 ≠ [] -> p2 ≠ [] ->
        es = p1 ++ p2 -> valid_epath (P := P) g x p1 z -> S z := Iff.rfl

example (g : G) (x y : V) (h : valid_epath (P := P) g x [] y) : x = y :=
  valid_epath_nil_inv g x y h
example (g : G) (x y : V) (e : E) (h : valid_epath (P := P) g x [e] y) : step_aux g e x y :=
  valid_epath_single_inv g x y e h

example : EdgeWeight (Type u) (Type w) := Build_EdgeWeight _ _ (fun _ _ => none)
example (d : EdgeWeight G E) (g : G) (e : E) :
    (match d with | Build_EdgeWeight _ _ f => f g e) = @weight G E d g e := by
  cases d
  rfl

end MinimalDependencies

section MaxMinDependencySlice

variable {A : Type a} {T : Type b} (le : T -> T -> Prop)

example := @min_object_of_subset T le A
example := @min_value_of_subset T le A
example := @min_value_of_subset_with_default T le A
example : Proper (Sets.equiv ==> Eq ==> Eq ==> Iff) (min_object_of_subset (A := A) le) := inferInstance
example : Proper (Sets.equiv ==> Eq ==> Eq ==> Iff) (min_value_of_subset (A := A) le) := inferInstance
example : Proper (Sets.equiv ==> Eq ==> Eq ==> Eq ==> Iff)
    (min_value_of_subset_with_default (A := A) le) := inferInstance
example := @min_unique (Option Int) Z_op_le Z_op_le_TotalOrder A
example := @min_default_unique (Option Int) Z_op_le Z_op_le_TotalOrder A

end MaxMinDependencySlice
