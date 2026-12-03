import GraphLibTests.PathGroupBehavior

namespace GraphLibTests.PathGroupContracts

open GraphLib AUXLib MaxMinLib

universe u v w p a b

section Contracts

variable {G : Type u} {V : Type v} {E : Type w} {P : Type p}
  [pg : Graph G V E] [gv : GValid G] [path : Path G V E P]
  [ep : EmptyPath G V E P path] [sp : SinglePath G V E P path]
  [cp : ConcatPath G V E P path] [d : Destruct1nPath G V E P path ep sp cp]
  [ew : EdgeWeight G E]

-- Symbolic lists detect associativity changes that concrete empty lists hide.
example (g : G) (x y : V) (l1 : List V) (z : V) (l2 l3 : List V) :
    valid_vpath (P := P) g x (l1 ++ (z :: (l2 ++ z :: l3))) y ->
    valid_vpath (P := P) g x (l1 ++ z :: l3) y :=
  valid_vpath_remove_cycle g x y l1 z l2 l3

example (g : G)
    {su : forall e x1 y1 x2 y2, step_aux g e x1 y1 -> step_aux g e x2 y2 ->
      (x1 = x2 /\ y1 = y2) \/ (x1 = y2 /\ x2 = y1)}
    (x y : V) (l1 : List E) (e : E) (l2 l3 : List E) :
    valid_epath (P := P) g x (l1 ++ (e :: (l2 ++ e :: l3))) y ->
    exists qs, valid_epath (P := P) g x qs y /\
      qs.length < (l1 ++ (e :: (l2 ++ e :: l3))).length /\
      forall f, List.Mem f qs -> List.Mem f (l1 ++ (e :: (l2 ++ e :: l3))) :=
  valid_epath_shorten_cycle g (step_aux_unique_undirected := su) x y l1 e l2 l3

example [su : StepUniqueDirected G V E] {g : G} {hg : gvalid g}
    (x : V) (es : List E) (y : V) (S : V -> Prop) (k : V) :
    is_epath_through_vset (P := P) g x es y (Sets.union S (Sets.singleton k)) ->
    is_epath_through_vset (P := P) g x es y S \/ exists pre mid suf,
      is_epath_through_vset (P := P) g x pre k S /\
      is_epath_through_vset (P := P) g k suf y S /\
      is_epath_through_vset (P := P) g k mid k (Sets.union S (Sets.singleton k)) /\
      es = pre ++ (mid ++ suf) :=
  is_epath_through_vset_split (g_valid := hg) x es y S k

example {g : G} (x : V) (es fs : List E) (y : V) (S : V -> Prop) :
    is_epath_through_vset (P := P) g x (es ++ fs) y S -> Not (es = []) -> Not (fs = []) ->
    exists z, S z /\ is_epath_through_vset (P := P) g x es z S /\
      is_epath_through_vset (P := P) g z fs y S :=
  is_epath_through_vset_app_inv x es fs y S

example (g : G) [su : StepUniqueUndirected G V E] {hg : gvalid g}
    (x : V) (es : List E) (y : V) : valid_epath (P := P) g x es y ->
      exists qs, is_simple_epath (P := P) g x qs y :=
  valid_epath_simple_directed g (g_valid := hg) x es y

example (S T : V -> Prop) (h : Sets.equiv S T) (g : G) (x y : V) (es : List E)
    (hp : is_epath_through_vset (P := P) g x es y S) :
    is_epath_through_vset (P := P) g x es y T := by
  rel_rw [<- h]
  exact hp

example (S T : V -> Prop) (h : Sets.equiv S T) (g : G) (x y : V) (z : Option Int)
    (hp : min_value_weight_epath_in_vset (P := P) g x y S z) :
    min_value_weight_epath_in_vset (P := P) g x y T z := by
  rel_rw [<- h]
  exact hp

example (f : G -> E -> Option Int) :
    @weight G E (Build_EdgeWeight G E f) = f := rfl

example (g : G) (x y : V) (h : valid_vpath (P := P) g x [x, y, x, y] y) :
    is_vpath_through_exactly_vset (P := P) g x [x, y, x, y] y
      (fun z => List.Mem z [y, x]) :=
  is_vpath_through_exactly_vset_correct g x [x, y, x, y] y h

example (g : G) (x y : V) (es : List E) (S : V -> Prop) :
    is_epath_through_exactly_vset (P := P) g x es y S <->
      valid_epath (P := P) g x es y /\ forall z, S z <-> exists pre suf,
        Not (pre = []) /\ Not (suf = []) /\
        valid_epath (P := P) g x pre z /\ valid_epath (P := P) g z suf y /\ pre ++ suf = es := Iff.rfl

end Contracts

section MaxMinSlice

variable {A : Type a} {T : Type b} (le : T -> T -> Prop)
  (X Y : A -> Prop) (f : A -> T) (h : Sets.equiv X Y)

example (x : A) : min_object_of_subset le X f x <->
    X x /\ forall y, X y -> le (f x) (f y) := Iff.rfl
example (n : T) : min_value_of_subset le X f n <->
    exists x, min_object_of_subset le X f x /\ f x = n := Iff.rfl
example (default n : T) : min_value_of_subset_with_default le X f default n <->
    (min_value_of_subset le X f n /\ le n default) \/
      ((forall x, X x -> le default (f x)) /\ n = default) := Iff.rfl
example (x : A) : min_object_of_subset le X f x <-> min_object_of_subset le Y f x :=
  (min_object_of_subset_congr le).proper X Y h f f rfl x x rfl
example (n : T) : min_value_of_subset le X f n <-> min_value_of_subset le Y f n :=
  (min_value_of_subset_congr le).proper X Y h f f rfl n n rfl
example (default n : T) : min_value_of_subset_with_default le X f default n <->
    min_value_of_subset_with_default le Y f default n :=
  (min_value_of_subset_with_default_congr le).proper X Y h f f rfl default default rfl n n rfl
example (f : A -> Option Int) (n m : Option Int) :
    min_value_of_subset Z_op_le X f n -> min_value_of_subset Z_op_le X f m -> n = m :=
  min_unique Z_op_le f X n m
example (f : A -> Option Int) (default n m : Option Int) :
    min_value_of_subset_with_default Z_op_le X f default n ->
    min_value_of_subset_with_default Z_op_le X f default m -> n = m :=
  min_default_unique Z_op_le f X default n m

end MaxMinSlice

namespace NegativeLoop

open GraphLibTests.PathGroupBehavior

inductive World | loop
instance : Graph World Nat Edge where
  vvalid _ _ := True
  evalid _ _ := True
  step_aux _ e x y := e = (0, 0) /\ x = 0 /\ y = 0
instance : GValid World where
  gvalid _ := True
instance weights : EdgeWeight World Edge where
  weight _ _ := some (-1)

theorem loop_valid (n : Nat) :
    valid_epath (P := Trail World) World.loop 0 (List.replicate n (0, 0)) 0 := by
  induction n with
  | zero => exact valid_epath_empty _ _
  | succ n ih =>
      exact valid_epath_cons _ _ _ _ _ _ (by exact And.intro rfl (And.intro rfl rfl)) ih

theorem weight_all (es : List Edge) :
    epath_weight World.loop es = some (-(es.length : Int)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      rw [epath_weight_cons, ih]
      change some ((-1) + -(es.length : Int)) = some (-((e :: es).length : Int))
      congr 1
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
      omega

theorem no_minimum (z : Option Int) :
    Not (min_value_weight_epath (P := Trail World) World.loop 0 0 z) := by
  intro hm
  rcases hm with hf | hd
  · cases hf.1 with
    | intro es hobj =>
      have hle := hobj.1.2 (List.replicate (es.length + 1) (0, 0)) (loop_valid (es.length + 1))
      rw [weight_all, weight_all] at hle
      change -(es.length : Int) <= -((List.replicate (es.length + 1) (0, 0)).length : Int) at hle
      simp only [List.length_replicate, Int.natCast_add, Int.natCast_one] at hle
      omega
  · have bad := hd.1 (List.replicate 1 (0, 0)) (loop_valid 1)
    change False at bad
    exact bad

#print axioms no_minimum

end NegativeLoop

end GraphLibTests.PathGroupContracts
