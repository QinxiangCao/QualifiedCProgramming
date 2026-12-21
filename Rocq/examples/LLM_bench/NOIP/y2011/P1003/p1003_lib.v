From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.
Definition CoordinateList (values : list Z) : Prop :=
 forall index, 0 <= index < Zlength values -> 0 <= Znth index values 0 <= 100000.
Definition RectangleCovers (left bottom width height x y : Z) : Prop :=
 left <= x <= left + width /\ bottom <= y <= bottom + height.
Definition CarpetCovers (left bottom width height : list Z) (index x y : Z) : Prop :=
 RectangleCovers (Znth index left 0) (Znth index bottom 0)
                 (Znth index width 0) (Znth index height 0) x y.
Definition UncoveredSuffix (left bottom width height : list Z) (start x y : Z) : Prop :=
 forall index, start <= index < Zlength left -> ~ CarpetCovers left bottom width height index x y.
Definition TopCarpet (left bottom width height : list Z) (x y answer : Z) : Prop :=
 (answer = -1 /\ UncoveredSuffix left bottom width height 0 x y) \/
 (1 <= answer <= Zlength left /\ CarpetCovers left bottom width height (answer - 1) x y /\
  UncoveredSuffix left bottom width height answer x y).
