From Stdlib Require Import ZArith List.
Import ListNotations.
Open Scope Z_scope.
Definition p1969_height (heights : list Z) (index : Z) : Z :=
  nth (Z.to_nat index) heights 0.
Definition p1969_input (width : Z) (heights : list Z) : Prop :=
  1 <= width <= 100000 /\ Z.of_nat (length heights) = width /\
  forall index, 0 <= index < width -> 0 <= p1969_height heights index <= 10000.
(* Each pair denotes a closed interval [left,right] increased by one.
   Coverage counts operations, including repeated identical intervals. *)
Definition p1969_covers (index : Z) (operation : Z * Z) : bool :=
  (fst operation <=? index) && (index <=? snd operation).
Definition p1969_plan (heights : list Z) (operations : list (Z * Z)) : Prop :=
  Forall (fun operation =>
    0 <= fst operation <= snd operation /\ snd operation < Z.of_nat (length heights)) operations /\
  forall index, 0 <= index < Z.of_nat (length heights) ->
    p1969_height heights index =
    Z.of_nat (length (filter (p1969_covers index) operations)).
(* Declarative minimum over all legal interval-operation plans. *)
Definition p1969_spec (heights : list Z) (answer : Z) : Prop :=
  (exists operations, p1969_plan heights operations /\
     Z.of_nat (length operations) = answer) /\
  (forall operations, p1969_plan heights operations ->
     answer <= Z.of_nat (length operations)).
Fixpoint p1969_rises_from (previous : Z) (heights : list Z) : Z :=
  match heights with
  | [] => 0
  | height :: tail => Z.max 0 (height-previous) + p1969_rises_from height tail
  end.
Definition p1969_prefix_cost (heights : list Z) (done : Z) : Z :=
  p1969_rises_from 0 (firstn (Z.to_nat done) heights).
Definition p1969_previous (heights : list Z) (done : Z) : Z :=
  if done =? 0 then 0 else p1969_height heights (done-1).
