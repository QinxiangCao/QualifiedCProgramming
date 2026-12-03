import GraphLib.reachable.path

namespace GraphLib

universe u v w p

variable {G : Type u} {V : Type v} {E : Type w} {P : Type p}
  [pg : Graph G V E] [gv : GValid G] [path : Path G V E P]
  [emptypath : EmptyPath G V E P path]

def is_path (g : G) (a : P) (x y : V) : Prop :=
  path_valid g a ∧ head a = x ∧ tail a = y

def is_empty_path (a : P) : Prop := ∃ x, a = (empty_path x : P)

def interior (l : List V) : List V := l.tail.dropLast

def is_path_through_vset (g : G) (a : P) (x y : V) (vset : V -> Prop) : Prop :=
  is_path g a x y ∧ ∀ z, z ∈ interior (vertex_in_path a) -> vset z

def is_simple_path (g : G) (a : P) (x y : V) : Prop :=
  is_path g a x y ∧ (vertex_in_path a).Nodup

end GraphLib
