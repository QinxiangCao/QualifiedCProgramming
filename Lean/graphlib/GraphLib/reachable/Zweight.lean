import GraphLib.reachable.path_basic
import MaxMinLib.Interface

namespace GraphLib

open MaxMinLib

universe u v w p

class EdgeWeight (G : Type u) (E : Type w) where
  weight : G -> E -> Option Int

export EdgeWeight (weight)

@[match_pattern] abbrev Build_EdgeWeight (G : Type u) (E : Type w) := @EdgeWeight.mk G E

def Zlist_sum : List (Option Int) -> Option Int := List.foldr Z_op_plus (some 0)

theorem Zlist_sum_cons (a : Option Int) (l : List (Option Int)) :
    Zlist_sum (a :: l) = Z_op_plus a (Zlist_sum l) := rfl

theorem Zlist_sum_app (l1 l2 : List (Option Int)) :
    Zlist_sum (l1 ++ l2) = Z_op_plus (Zlist_sum l1) (Zlist_sum l2) := by
  induction l1 with
  | nil => exact (Z_op_plus_O_l _).symm
  | cons a l ih =>
      change Z_op_plus a (Zlist_sum (l ++ l2)) = _
      rw [ih, Zlist_sum_cons, Z_op_plus_assoc]

variable {G : Type u} {V : Type v} {E : Type w} {P : Type p}
  [pg : Graph G V E] [gv : GValid G] [ew : EdgeWeight G E] [path : Path G V E P]

def path_weight (g : G) (a : P) : Option Int :=
  Zlist_sum ((edge_in_path a).map (weight g))

def min_weight_path (g : G) (x y : V) (a : P) : Prop :=
  min_object_of_subset Z_op_le (fun a => is_path g a x y) (path_weight g) a

def min_weight_distance (g : G) (x y : V) (z : Option Int) : Prop :=
  min_value_of_subset_with_default Z_op_le (fun a : P => is_path g a x y) (path_weight g) none z

def min_weight_path_in_vset (g : G) (x y : V) (vset : V -> Prop) (a : P) : Prop :=
  min_object_of_subset Z_op_le (fun a => is_path_through_vset g a x y vset) (path_weight g) a

def min_weight_distance_in_vset (g : G) (x y : V) (vset : V -> Prop) (z : Option Int) : Prop :=
  min_value_of_subset_with_default Z_op_le
    (fun a : P => is_path_through_vset g a x y vset) (path_weight g) none z

end GraphLib
