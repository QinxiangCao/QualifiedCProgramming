import ClosureTests

open scoped SetsNotation

universe u v w z r s t i j

-- All index/auxiliary levels remain available, including when neither is zero.
example {A : Type u} {B : Type v} : Sets.SETS.{max u v,i,j} (A -> B -> Prop) := inferInstance
example {A : Type u} {B : Type v} : SETS_Properties.{max u v,i,j} (A -> B -> Prop) := inferInstance
example {A : Type u} {B : Type v} : SETS_Algebra_Properties.{max u v,i,j} (A -> B -> Prop) := inferInstance
example {A : Type u} {B : Type v} : SETS_Classical_Properties.{max u v,i,j} (A -> B -> Prop) := inferInstance

example : Sets.SETS (Type -> Prop) := inferInstance
example : Sets.SETS (Type -> Nat -> Prop) := inferInstance
example : Sets.SETS (Nat -> Type -> Prop) := inferInstance

section LocalInstance

local instance : Sets.SETS.{0,0,0} Prop :=
  { Sets.Prop_SETS with union := fun _ _ => False }

-- Default universe providers must not override a caller's local interpretation.
example (P Q : Prop) : Sets.union P Q ↔ False := Iff.rfl

end LocalInstance

example {A : Type u} (P Q : A -> Prop) : Sets.equiv (Sets.intersect P Q) (Sets.intersect Q P) :=
  Sets_intersect_comm P Q
example {A : Type u} (P : A -> Prop) : Sets.equiv (Sets.union (Sets.complement P) P) Sets.full :=
  Sets_complement_self_union P

example {I : Type i} {A : Type u} {B : Type v} (xs : I -> A -> B -> Prop) (a : A) (b : B) :
    Sets.indexed_union xs a b ↔ ∃ n, xs n a b := Iff.rfl
example {I : Type i} {A : Type u} (xs : I -> A -> Prop) (a : A) :
    Sets.indexed_intersect xs a ↔ ∀ n, xs n a := Iff.rfl

example {I : Type i} {A : Type u} (xs : I -> A -> Prop) (a : A)
    (h : ∃ n, xs n a) : Sets.indexed_union xs a := by
  sets_unfold
  guard_target = ∃ n, xs n a
  exact h

example {I : Type i} {A : Type u} (xs : I -> A -> Prop) (a : A)
    (h : Sets.indexed_intersect xs a) : ∀ n, xs n a := by
  sets_unfold at h
  guard_hyp h : ∀ n, xs n a
  exact h

example (xs : Nat -> Type -> Prop) (A : Type) :
    Sets.indexed_union xs A ↔ ∃ n, xs n A := Iff.rfl
example (xs : Type -> Nat -> Prop) (n : Nat) :
    Sets.indexed_union xs n ↔ ∃ A, xs A n := Iff.rfl
example (xs : Type 1 -> Type -> Prop) (A : Type) :
    Sets.indexed_union xs A ↔ ∃ B, xs B A := Iff.rfl

example {I : Type i} {T : Type u} [Sets.SETS.{u,i,j} T] [SETS_Properties T]
    (xs : I -> T) (n : I) : Sets.included (xs n) (Sets.indexed_union xs) :=
  Sets_included_indexed_union n xs

-- One abstract dictionary supports Nat indexing and carrier-indexed general unions.
example {T : Type u} [Sets.SETS.{u,0,u} T] [SETS_Properties T]
    (xs : Nat -> T) (p : T -> Prop) :
    Sets.included (Sets.indexed_union xs) (Sets.union (Sets.indexed_union xs) (Sets.general_union p)) :=
  Sets_included_union1 _ _

example {I : Type j} {A : Type u} (p : I -> Prop) (q : I -> A -> Prop) (a : A) :
    (Sets.exists_aux (Sets.conj_aux (Sets.Qaux p) (Sets.Paux q)) : A -> Prop) a ↔
      ∃ n, p n ∧ q n a := Iff.rfl
example {A : Type u} (p : (A -> Prop) -> Prop) (a : A) :
    Sets.general_union p a ↔ ∃ q, p q ∧ q a := Iff.rfl
example {A : Type u} (p : (A -> Prop) -> Prop) (a : A) :
    Sets.general_intersect p a ↔ ∀ q, p q -> q a := Iff.rfl

example {A : Type u} {B : Type v} {C : Type w} :
    Rels.RELS (A -> B -> Prop) (B -> C -> Prop) (A -> C -> Prop) := inferInstance
example {A : Type u} {B : Type v} {C : Type w} :
    RELS_Properties.{max u v,max v w,max u w,i}
      (A -> B -> Prop) (B -> C -> Prop) (A -> C -> Prop) := inferInstance
example {A : Type u} {B : Type v} {C : Type w} {D : Type z} :
    RELS_Assoc (A -> B -> Prop) (B -> C -> Prop) (C -> D -> Prop)
      (A -> C -> Prop) (B -> D -> Prop) (A -> D -> Prop) := inferInstance
example {A : Type u} {B : Type v} :
    RELS_LeftId (A -> A -> Prop) (A -> B -> Prop) := inferInstance
example {A : Type u} {B : Type v} :
    RELS_RightId (A -> B -> Prop) (B -> B -> Prop) := inferInstance
example {A : Type u} {B : Type v} {C : Type w} : AUXLib.Proper
    (AUXLib.respectful Sets.included (AUXLib.respectful Sets.included Sets.included))
    (@Rels.concat (A -> B -> Prop) (B -> C -> Prop) (A -> C -> Prop) inferInstance) := inferInstance

section Constructors

variable {R : Type r} {S : Type s} {T : Type t}
  [rel : Rels.RELS R S T] [sr : Sets.SETS.{r,i,r} R]
  [ss : Sets.SETS.{s,i,s} S] [st : Sets.SETS.{t,i,t} T]

example [h : RELS_Properties R S T] : RELS_Properties R S T :=
  Build_RELS_Properties R S T rel sr ss st
    Rels_concat_union_distr_r Rels_concat_union_distr_l
    (fun I => @Rels_concat_indexed_union_distr_r R S T rel sr ss st h I)
    (fun I => @Rels_concat_indexed_union_distr_l R S T rel sr ss st h I)
    Rels_concat_mono Rels_concat_general_union_distr_r Rels_concat_general_union_distr_l

example (h : RELS_Properties R S T) {I : Type i} (xs : I -> R) (y : S) :
    Sets.equiv (Rels.concat (T := T) (Sets.indexed_union xs) y)
      (Sets.indexed_union (fun n => Rels.concat (T := T) (xs n) y)) :=
  match h with
  | Build_RELS_Properties _ _ _ _ _ _ _ _ _ indexed_r _ _ _ _ => indexed_r I xs y

example (h : RELS_Properties R S T) {I : Type i} (x : R) (ys : I -> S) :
    Sets.equiv (Rels.concat (T := T) x (Sets.indexed_union ys))
      (Sets.indexed_union (fun n => Rels.concat (T := T) x (ys n))) := by
  cases h with
  | mk _ _ _ indexed_l _ _ _ => exact indexed_l x ys

end Constructors

section Closures

variable {A : Type u}

example (R : A -> A -> Prop) (x y : A) : nsteps R 0 x y ↔ x = y := Iff.rfl
example (R : A -> A -> Prop) (n : Nat) (x z : A) :
    nsteps R (n + 1) x z ↔ ∃ y, R x y ∧ nsteps R n y z := Iff.rfl
example (R : A -> A -> Prop) (x z : A) :
    clos_refl_trans R x z ↔ ∃ n : Nat, nsteps R n x z := Iff.rfl

example (R : A -> A -> Prop) (x y z : A) (h : R x y) (h' : clos_refl_trans R y z) :
    clos_refl_trans R x z := by
  closure_test_shapes
    transitivity_1n y
    · guard_target = R x y
      exact h
    · guard_target = clos_refl_trans R y z
      exact h'

example (R : A -> A -> Prop) (x y z : A) (h : clos_refl_trans R x y) (h' : R y z) :
    clos_refl_trans R x z := by
  closure_test_shapes
    transitivity_n1 y
    · guard_target = clos_refl_trans R x y
      exact h
    · guard_target = R y z
      exact h'

example (R : A -> A -> Prop) (x y z : A) (h : R x y) (h' : clos_refl_trans R y z) :
    clos_refl_trans R x z := by
  closure_test_shapes
    transitivity_1n_General
    exact ⟨y, h, h'⟩

example (R : A -> A -> Prop) (x y z : A) (h : clos_refl_trans R x y) (h' : R y z) :
    clos_refl_trans R x z := by
  closure_test_shapes
    transitivity_n1_General
    exact ⟨y, h, h'⟩

-- The native and custom eliminators must infer the state universe even when
-- the goal does not constrain it (the True case caught a raw mkAppN bug).
example (R : A -> A -> Prop) {x z : A} (h : clos_refl_trans R x z) : True := by
  induction_1n h <;> trivial
example (R : A -> A -> Prop) {x z : A} (h : clos_refl_trans R x z) : True := by
  induction_n1 h <;> trivial
example (R : A -> A -> Prop) (P : A -> Prop)
    (hstep : ∀ a b, R a b -> P a -> P b) {x z : A}
    (h : clos_refl_trans R x z) (hx : P x) : P z := by
  induction_1n h <;> grind
example (R : A -> A -> Prop) (P : A -> Prop)
    (hstep : ∀ a b, R a b -> P a -> P b) {x z : A}
    (h : clos_refl_trans R x z) (hx : P x) : P z := by
  induction_n1 h <;> grind

end Closures

private abbrev Trace (A : Type u) := A -> List Nat -> A -> Prop

section Accumulated

variable {A : Type u}
  [props : RELS_Properties (Trace A) (Trace A) (Trace A)]
  [assoc : RELS_Assoc (Trace A) (Trace A) (Trace A) (Trace A) (Trace A) (Trace A)]
  [leftId : RELS_LeftId (Trace A) (Trace A)] [rightId : RELS_RightId (Trace A) (Trace A)]

include props assoc leftId rightId

example (R : Trace A) (a b c : A) (xs ys : List Nat)
    (hab : R a xs b) (hbc : clos_refl_trans R b ys c) :
    clos_refl_trans R a (xs ++ ys) c := by
  closure_test_shapes
    transitivity_1n b ys xs
    · guard_target = Rels.app xs ys = xs ++ ys
      rfl
    · exact hab
    · exact hbc

example (R : Trace A) (a b c : A) (xs ys : List Nat)
    (hab : clos_refl_trans R a xs b) (hbc : R b ys c) :
    clos_refl_trans R a (xs ++ ys) c := by
  closure_test_shapes
    transitivity_n1 b ys xs
    · guard_target = Rels.app xs ys = xs ++ ys
      rfl
    · exact hab
    · exact hbc

end Accumulated

#print axioms rt_trans
#print axioms clos_refl_trans_induction_1n
#print axioms clos_refl_trans_induction_n1
#print axioms Build_RELS_Properties

-- No SETS_Algebra_Properties, inhabitance or index/carrier universe equality.
section IndexedSourceUpdate
variable {I : Type i} {T : Type u} [Sets.SETS.{u,i,j} T] [SETS_Properties T]
example (A B : I → T) : Sets.equiv (Sets.indexed_union (Sets.union A B))
    (Sets.union (Sets.indexed_union A) (Sets.indexed_union B)) :=
  Sets_indexed_union_union_distr A B
example : Sets.equiv (Sets.indexed_union (Sets.empty : I → T)) Sets.empty :=
  Sets_indexed_union_empty
example (A : I → T) (h : Sets.equiv A (Sets.empty : I → T)) :
    Sets.equiv (Sets.indexed_union A) Sets.empty := Sets_indexed_union_empty_of A h
example (A B : I → T) : Sets.equiv (Sets.indexed_intersect (Sets.intersect A B))
    (Sets.intersect (Sets.indexed_intersect A) (Sets.indexed_intersect B)) :=
  Sets_indexed_intersect_intersect_distr A B
example : Sets.equiv (Sets.indexed_intersect (Sets.full : I → T)) Sets.full :=
  Sets_indexed_intersect_full
example (A : I → T) (h : Sets.equiv A (Sets.full : I → T)) :
    Sets.equiv (Sets.indexed_intersect A) Sets.full := Sets_indexed_intersect_full_of A h
end IndexedSourceUpdate
example : Sets.equiv (Sets.indexed_union (Sets.empty : Empty → Prop)) Sets.empty :=
  Sets_indexed_union_empty
example : Sets.equiv (Sets.indexed_intersect (Sets.full : Empty → Prop)) Sets.full :=
  Sets_indexed_intersect_full
#print axioms Sets_indexed_union_union_distr
#print axioms Sets_indexed_union_empty
#print axioms Sets_indexed_union_empty_of
#print axioms Sets_indexed_intersect_intersect_distr
#print axioms Sets_indexed_intersect_full
#print axioms Sets_indexed_intersect_full_of
