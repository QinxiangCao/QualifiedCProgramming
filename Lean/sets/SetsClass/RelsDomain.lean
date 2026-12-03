import Std.Tactic
import Lean.Elab.Tactic
import Lean.Meta.AppBuilder
import Lean.Meta.Tactic.Apply
import Lean.Meta.Tactic.Clear
import Lean.Meta.Tactic.Intro
import Lean.Meta.Tactic.Revert
import Lean.Util.CollectFVars
import Lean.Util.ReplaceExpr
import SetsClass.SetsDomain

universe a b c d r s t u v p q h p12 q23 p123 x1 x2 x3 x12 x23 x123 k i j

namespace Rels

class ACCUM (I1 : Type p) (I2 : Type q) (I : Type k) where
  app : I1 -> I2 -> I

class ACCUM_NIL (I : Type k) where
  nil : I

class ACCUM_EQ (I : Type k) where
  i_equiv : I -> I -> Prop

class PRE_RELS (A : Type a) (R : Type r) (S : Type s) (T : Type t) where
  concat_aux : R -> S -> A -> T

class PRE_RELS_ID (A : Type a) (R : Type r) where
  id_aux : A -> R

class RELS (R : Type r) (S : Type s) (T : Type t) where
  concat : R -> S -> T

class RELS_ID (R : Type r) where
  id : R

class RELS_TEST (S : Type s) (R : Type r) where
  test : S -> R

abbrev app {I1 : Type p} {I2 : Type q} {I : Type k} [a : ACCUM I1 I2 I] : I1 -> I2 -> I := a.app
abbrev nil {I : Type k} [n : ACCUM_NIL I] : I := n.nil
abbrev i_equiv {I : Type k} [e : ACCUM_EQ I] : I -> I -> Prop := e.i_equiv
abbrev concat_aux {A : Type a} {R : Type r} {S : Type s} {T : Type t} [r : PRE_RELS A R S T] : R -> S -> A -> T :=
  r.concat_aux
abbrev id_aux {A : Type a} {R : Type r} [r : PRE_RELS_ID A R] : A -> R := r.id_aux
abbrev concat {R : Type r} {S : Type s} {T : Type t} [r : RELS R S T] : R -> S -> T := r.concat
abbrev id {R : Type r} [r : RELS_ID R] : R := r.id
abbrev test {S : Type s} {R : Type r} [r : RELS_TEST S R] : S -> R := r.test

end Rels

instance Prop_PRE_RELS (A : Type a) (S : Type s) [Sets.SETS.{s,i,j} S] :
    Rels.PRE_RELS A (A -> Prop) S S where
  concat_aux X Y a := Sets.intersect (Sets.test1 X a) Y

instance Prop_PRE_RELS_ID (A : Type a) : Rels.PRE_RELS_ID A (A -> Prop) where
  id_aux a b := a = b

instance lift_PRE_RELS (I1 : Type p) (I2 : Type p) (I : Type k) (A : Type a) (R : Type r) (S : Type s) (T : Type t) [Rels.PRE_RELS A R S T]
    [Rels.ACCUM I1 I2 I] [Sets.SETS.{t,p,j} T] :
    Rels.PRE_RELS A (I1 -> R) (I2 -> S) (I -> T) where
  concat_aux X Y a i :=
    Sets.indexed_union (fun i2 =>
      Sets.indexed_union (fun i1 =>
        Sets.intersect (Sets.prop_inj (Rels.app i1 i2 = i))
          (Rels.concat_aux (X i1) (Y i2) a)))

instance lift_PRE_RELS_ID (I : Type k) (A : Type a) (T : Type t) [Rels.PRE_RELS_ID A T]
    [Rels.ACCUM_NIL I] [Sets.SETS.{t,i,j} T] :
    Rels.PRE_RELS_ID A (I -> T) where
  id_aux a i :=
    Sets.intersect (Sets.prop_inj (i = Rels.nil)) (Rels.id_aux a)

instance Derived_RELS (B : Type b) (A : Type a) (R : Type r) (S : Type s) (T : Type t) [Rels.PRE_RELS A R S T]
    [Sets.SETS.{t,a,j} T] : Rels.RELS (B -> R) (A -> S) (B -> T) where
  concat X Y a := Sets.indexed_union (fun b => Rels.concat_aux (X a) (Y b) b)

instance Derived_RELS_ID (A : Type a) (T : Type t) [Rels.PRE_RELS_ID A T] [Sets.SETS.{t,i,j} T] :
    Rels.RELS_ID (A -> T) where
  id := Rels.id_aux

instance Derived_RELS_TEST (A : Type a) (T : Type t) [Rels.PRE_RELS_ID A T] [Sets.SETS.{t,i,j} T] :
    Rels.RELS_TEST (A -> Prop) (A -> T) where
  test X := Sets.filter1 X Rels.id

attribute [sets_unfold_simps] Rels.concat_aux Rels.id_aux Rels.concat Rels.id Rels.test
  Prop_PRE_RELS Prop_PRE_RELS_ID lift_PRE_RELS lift_PRE_RELS_ID Derived_RELS
  Derived_RELS_ID Derived_RELS_TEST

class ACCUM_Assoc (I1 : Type p) (I2 : Type q) (I3 : Type h) (I12 : Type p12) (I23 : Type q23) (I123 : Type p123)
    [acc12 : Rels.ACCUM I1 I2 I12] [acc23 : Rels.ACCUM I2 I3 I23]
    [acc123l : Rels.ACCUM I12 I3 I123]
    [acc123r : Rels.ACCUM I1 I23 I123] : Prop where
  Rels_app_assoc : forall (i1 : I1) (i2 : I2) (i3 : I3),
    @Rels.app I12 I3 I123 acc123l (@Rels.app I1 I2 I12 acc12 i1 i2) i3 =
      @Rels.app I1 I23 I123 acc123r i1 (@Rels.app I2 I3 I23 acc23 i2 i3)

class ACCUM_LeftId (I1 : Type p) (I2 : Type q) [acc : Rels.ACCUM I1 I2 I2]
    [accNil : Rels.ACCUM_NIL I1] : Prop where
  Rels_app_nil_l_setoid : forall i : I2,
    @Rels.app I1 I2 I2 acc (@Rels.nil I1 accNil) i = i

class ACCUM_RightId (I1 : Type p) (I2 : Type q) [acc : Rels.ACCUM I1 I2 I1]
    [accNil : Rels.ACCUM_NIL I2] : Prop where
  Rels_app_nil_r_setoid : forall i : I1,
    @Rels.app I1 I2 I1 acc i (@Rels.nil I2 accNil) = i

namespace ListConn

instance list_ACC (A : Type a) : Rels.ACCUM (List A) (List A) (List A) where
  app := List.append

instance list_ACC_Nil (A : Type a) : Rels.ACCUM_NIL (List A) where
  nil := []

instance list_ACC_LeftId (A : Type a) :
    _root_.ACCUM_LeftId (List A) (List A) where
  Rels_app_nil_l_setoid := by intro i; rfl

instance list_ACC_RightId (A : Type a) :
    _root_.ACCUM_RightId (List A) (List A) where
  Rels_app_nil_r_setoid := List.append_nil

instance list_ACC_Assoc (A : Type a) :
    _root_.ACCUM_Assoc (List A) (List A) (List A) (List A) (List A) (List A) where
  Rels_app_assoc := List.append_assoc

end ListConn

class RELS_Properties (R : Type r) (S : Type s) (T : Type t) [Rels.RELS R S T]
    [Sets.SETS R] [Sets.SETS S] [Sets.SETS T] : Prop where
  Rels_concat_union_distr_r : ∀ (x1 x2 : R) (y : S),
    Sets.equiv (Rels.concat (T := T) (Sets.union x1 x2) y)
      (Sets.union (Rels.concat (T := T) x1 y) (Rels.concat (T := T) x2 y))
  Rels_concat_union_distr_l : ∀ (x : R) (y1 y2 : S),
    Sets.equiv (Rels.concat (T := T) x (Sets.union y1 y2))
      (Sets.union (Rels.concat (T := T) x y1) (Rels.concat (T := T) x y2))
  Rels_concat_indexed_union_distr_r : ∀ {I : Type k} (xs : I -> R) (y : S),
    Sets.equiv (Rels.concat (T := T) (Sets.indexed_union xs) y)
      (Sets.indexed_union (fun i => Rels.concat (T := T) (xs i) y))
  Rels_concat_indexed_union_distr_l : ∀ {I : Type k} (x : R) (ys : I -> S),
    Sets.equiv (Rels.concat (T := T) x (Sets.indexed_union ys))
      (Sets.indexed_union (fun i => Rels.concat (T := T) x (ys i)))
  Rels_concat_mono : AUXLib.Proper
    (AUXLib.respectful Sets.included (AUXLib.respectful Sets.included Sets.included))
    (@Rels.concat R S T _)
  Rels_concat_general_union_distr_r : ∀ (xs : R -> Prop) (y : S),
    Sets.equiv (Rels.concat (T := T) (Sets.general_union xs) y)
      (Sets.general_union (fun z => ∃ x, xs x ∧ z = Rels.concat (T := T) x y))
  Rels_concat_general_union_distr_l : ∀ (x : R) (ys : S -> Prop),
    Sets.equiv (Rels.concat (T := T) x (Sets.general_union ys))
      (Sets.general_union (fun z => ∃ y, ys y ∧ z = Rels.concat (T := T) x y))

export RELS_Properties (Rels_concat_union_distr_r Rels_concat_union_distr_l
  Rels_concat_indexed_union_distr_r Rels_concat_indexed_union_distr_l
  Rels_concat_mono Rels_concat_general_union_distr_r Rels_concat_general_union_distr_l)
attribute [instance] RELS_Properties.Rels_concat_mono

class RELS_Assoc (X1 : Type x1) (X2 : Type x2) (X3 : Type x3) (X12 : Type x12) (X23 : Type x23) (X123 : Type x123)
    [Rels.RELS X1 X2 X12] [Rels.RELS X12 X3 X123]
    [Rels.RELS X2 X3 X23] [Rels.RELS X1 X23 X123] [Sets.SETS.{x123,k,j} X123] : Prop where
  Rels_concat_assoc : ∀ (x : X1) (y : X2) (z : X3),
    Sets.equiv (Rels.concat (T := X123) (Rels.concat (T := X12) x y) z)
      (Rels.concat (T := X123) x (Rels.concat (T := X23) y z))

class RELS_LeftId (X : Type u) (Y : Type v) [Rels.RELS X Y Y] [Rels.RELS_ID X]
    [Sets.SETS.{v,k,j} Y] : Prop where
  Rels_concat_id_l : ∀ y : Y, Sets.equiv (Rels.concat (Rels.id (R := X)) y) y

class RELS_RightId (X : Type u) (Y : Type v) [Rels.RELS X Y X] [Rels.RELS_ID Y]
    [Sets.SETS.{u,k,j} X] : Prop where
  Rels_concat_id_r : ∀ x : X, Sets.equiv (Rels.concat x (Rels.id (R := Y))) x

export RELS_Assoc (Rels_concat_assoc)
export RELS_LeftId (Rels_concat_id_l)
export RELS_RightId (Rels_concat_id_r)

@[match_pattern] abbrev Build_RELS_Properties (R : Type r) (S : Type s) (T : Type t) (rel : Rels.RELS R S T)
    (sr : Sets.SETS R) (ss : Sets.SETS S) (st : Sets.SETS T)
    (union_r : ∀ (x1 x2 : R) (y : S),
      Sets.equiv (Rels.concat (T := T) (Sets.union x1 x2) y)
        (Sets.union (Rels.concat (T := T) x1 y) (Rels.concat (T := T) x2 y)))
    (union_l : ∀ (x : R) (y1 y2 : S),
      Sets.equiv (Rels.concat (T := T) x (Sets.union y1 y2))
        (Sets.union (Rels.concat (T := T) x y1) (Rels.concat (T := T) x y2)))
    (indexed_r : ∀ (I : Type k) (xs : I -> R) (y : S),
      Sets.equiv (Rels.concat (T := T) (Sets.indexed_union xs) y)
        (Sets.indexed_union (fun i => Rels.concat (T := T) (xs i) y)))
    (indexed_l : ∀ (I : Type k) (x : R) (ys : I -> S),
      Sets.equiv (Rels.concat (T := T) x (Sets.indexed_union ys))
        (Sets.indexed_union (fun i => Rels.concat (T := T) x (ys i))))
    (mono : AUXLib.Proper
      (AUXLib.respectful Sets.included (AUXLib.respectful Sets.included Sets.included))
      (@Rels.concat R S T rel))
    (general_r : ∀ (xs : R -> Prop) (y : S),
      Sets.equiv (Rels.concat (T := T) (Sets.general_union xs) y)
        (Sets.general_union (fun z => ∃ x, xs x ∧ z = Rels.concat (T := T) x y)))
    (general_l : ∀ (x : R) (ys : S -> Prop),
      Sets.equiv (Rels.concat (T := T) x (Sets.general_union ys))
        (Sets.general_union (fun z => ∃ y, ys y ∧ z = Rels.concat (T := T) x y))) :
    @RELS_Properties R S T rel sr ss st :=
  ⟨union_r, union_l, @indexed_r, @indexed_l, mono, general_r, general_l⟩

@[match_pattern] abbrev Build_RELS_Assoc (X1 : Type x1) (X2 : Type x2) (X3 : Type x3) (X12 : Type x12) (X23 : Type x23) (X123 : Type x123)
    (r12 : Rels.RELS X1 X2 X12) (r123l : Rels.RELS X12 X3 X123)
    (r23 : Rels.RELS X2 X3 X23) (r123r : Rels.RELS X1 X23 X123)
    (sets : Sets.SETS X123) := @RELS_Assoc.mk X1 X2 X3 X12 X23 X123 r12 r123l r23 r123r sets

@[match_pattern] abbrev Build_RELS_LeftId (X : Type u) (Y : Type v) (rel : Rels.RELS X Y Y)
    (rid : Rels.RELS_ID X) (sets : Sets.SETS Y) := @RELS_LeftId.mk X Y rel rid sets

@[match_pattern] abbrev Build_RELS_RightId (X : Type u) (Y : Type v) (rel : Rels.RELS X Y X)
    (rid : Rels.RELS_ID Y) (sets : Sets.SETS X) := @RELS_RightId.mk X Y rel rid sets

-- Concrete instances for the reached function-relation carrier. The generic PRE_RELS
-- derivation hierarchy remains outside this dependency slice.
private instance binaryRelsProperties (A : Type a) (B : Type b) (C : Type c) :
    RELS_Properties.{max a b, max b c, max a c, k} (A -> B -> Prop) (B -> C -> Prop) (A -> C -> Prop) where
  Rels_concat_union_distr_r := by
    intro x1 x2 y a c
    constructor
    · rintro ⟨b, hx | hx, hy⟩
      · exact Or.inl ⟨b, hx, hy⟩
      · exact Or.inr ⟨b, hx, hy⟩
    · rintro (⟨b, hx, hy⟩ | ⟨b, hx, hy⟩)
      · exact ⟨b, Or.inl hx, hy⟩
      · exact ⟨b, Or.inr hx, hy⟩
  Rels_concat_union_distr_l := by
    intro x y1 y2 a c
    constructor
    · rintro ⟨b, hx, hy | hy⟩
      · exact Or.inl ⟨b, hx, hy⟩
      · exact Or.inr ⟨b, hx, hy⟩
    · rintro (⟨b, hx, hy⟩ | ⟨b, hx, hy⟩)
      · exact ⟨b, hx, Or.inl hy⟩
      · exact ⟨b, hx, Or.inr hy⟩
  Rels_concat_indexed_union_distr_r := by
    intro I xs y a c
    constructor
    · rintro ⟨b, ⟨i, hx⟩, hy⟩; exact ⟨i, b, hx, hy⟩
    · rintro ⟨i, b, hx, hy⟩; exact ⟨b, ⟨i, hx⟩, hy⟩
  Rels_concat_indexed_union_distr_l := by
    intro I x ys a c
    constructor
    · rintro ⟨b, hx, ⟨i, hy⟩⟩; exact ⟨i, b, hx, hy⟩
    · rintro ⟨i, b, hx, hy⟩; exact ⟨b, hx, ⟨i, hy⟩⟩
  Rels_concat_mono := ⟨by
    intro x1 x2 hx y1 y2 hy a c
    rintro ⟨b, hb, hc⟩; exact ⟨b, hx a b hb, hy b c hc⟩⟩
  Rels_concat_general_union_distr_r := by
    intro xs y a c
    constructor
    · rintro ⟨b, ⟨x, hx, hab⟩, hbc⟩
      exact ⟨Rels.concat x y, ⟨x, hx, rfl⟩, b, hab, hbc⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, b, hab, hbc⟩
      exact ⟨b, ⟨x, hx, hab⟩, hbc⟩
  Rels_concat_general_union_distr_l := by
    intro x ys a c
    constructor
    · rintro ⟨b, hab, ⟨y, hy, hbc⟩⟩
      exact ⟨Rels.concat x y, ⟨y, hy, rfl⟩, b, hab, hbc⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, b, hab, hbc⟩
      exact ⟨b, hab, ⟨y, hy, hbc⟩⟩

private instance binaryRelsAssoc (A : Type a) (B : Type b) (C : Type c) (D : Type d) :
    RELS_Assoc.{max a b, max b c, max c d, max a c, max b d, max a d, k, j}
      (A -> B -> Prop) (B -> C -> Prop) (C -> D -> Prop)
      (A -> C -> Prop) (B -> D -> Prop) (A -> D -> Prop) where
  Rels_concat_assoc := by
    intro x y z a d
    constructor
    · rintro ⟨c, ⟨b, hab, hbc⟩, hcd⟩; exact ⟨b, hab, c, hbc, hcd⟩
    · rintro ⟨b, hab, c, hbc, hcd⟩; exact ⟨c, ⟨b, hab, hbc⟩, hcd⟩

private instance binaryRelsLeftId (A : Type a) (B : Type b) :
    RELS_LeftId.{a, max a b, k, j} (A -> A -> Prop) (A -> B -> Prop) where
  Rels_concat_id_l := by
    intro y a b
    constructor
    · rintro ⟨_, rfl, h⟩; exact h
    · intro h; exact ⟨a, rfl, h⟩

private instance binaryRelsRightId (A : Type a) (B : Type b) :
    RELS_RightId.{max a b, b, k, j} (A -> B -> Prop) (B -> B -> Prop) where
  Rels_concat_id_r := by
    intro x a b
    constructor
    · rintro ⟨_, h, rfl⟩; exact h
    · intro h; exact ⟨b, h, rfl⟩

def nsteps {X : Type u} [Rels.RELS X X X] [Rels.RELS_ID X]
    (x : X) : Nat -> X
  | 0 => Rels.id
  | n + 1 => Rels.concat x (nsteps x n)

def clos_refl_trans {X : Type u} [Rels.RELS X X X] [Rels.RELS_ID X]
    [Sets.SETS.{u,0,j} X] (x : X) : X :=
  Sets.indexed_union (nsteps x)

def nsteps' {X : Type u} [Rels.RELS X X X] [Rels.RELS_ID X]
    (x : X) : Nat -> X
  | 0 => Rels.id
  | n + 1 => Rels.concat (nsteps' x n) x

theorem nsteps_rt {X : Type u} [Rels.RELS X X X] [Rels.RELS_ID X]
    [Sets.SETS.{u,0,j} X] [SETS_Properties X] (x : X) (n : Nat) :
    Sets.included (nsteps x n) (clos_refl_trans x) :=
  Sets_included_indexed_union (I := Nat) n (nsteps x)

section GenericClosure

private theorem equivIncluded {X : Type u} [Sets.SETS X] [SETS_Properties X]
    {a b : X} (h : Sets.equiv a b) : Sets.included a b :=
  (Sets_equiv_Sets_included a b).mp h |>.1

variable {X : Type u} [Rels.RELS X X X] [Rels.RELS_ID X] [Sets.SETS.{u,0,u} X]
  [RELS_Properties X X X] [assoc : RELS_Assoc X X X X X X] [leftId : RELS_LeftId X X]
  [SETS_Properties X]

private theorem nstepsConcatIncluded (x : X) (n m : Nat) :
    Sets.included (Rels.concat (T := X) (nsteps x n) (nsteps x m)) (nsteps x (n + m)) := by
  induction n with
  | zero => simpa only [Nat.zero_add, nsteps] using
      (equivIncluded (Rels_concat_id_l (X := X) (nsteps x m)))
  | succ n ih =>
    simp only [Nat.succ_add, nsteps]
    apply AUXLib.Transitive.trans (R := Sets.included) _ _ _
      (equivIncluded (assoc.Rels_concat_assoc x (nsteps x n) (nsteps x m)))
    exact (Rels_concat_mono (R := X) (S := X) (T := X)).proper _ _
      (AUXLib.Reflexive.refl x) _ _ ih

theorem rt_trans (x : X) :
    Sets.included (Rels.concat (T := X) (clos_refl_trans x) (clos_refl_trans x)) (clos_refl_trans x) := by
  apply AUXLib.Transitive.trans (R := Sets.included) _ _ _
    (equivIncluded (Rels_concat_indexed_union_distr_r (nsteps x) (clos_refl_trans x)))
  apply Sets_indexed_union_included
  intro n
  apply AUXLib.Transitive.trans (R := Sets.included) _ _ _
    (equivIncluded (Rels_concat_indexed_union_distr_l (nsteps x n) (nsteps x)))
  apply Sets_indexed_union_included
  intro m
  exact AUXLib.Transitive.trans (R := Sets.included) _ _ _
    (nstepsConcatIncluded x n m) (nsteps_rt x (n + m))

-- These assumptions are retained even though this proof needs only distribution.
set_option linter.unusedSectionVars false in
include assoc leftId in
theorem rt_trans_1n (x : X) :
    Sets.included (Rels.concat (T := X) x (clos_refl_trans x)) (clos_refl_trans x) := by
  apply AUXLib.Transitive.trans (R := Sets.included) _ _ _
    (equivIncluded (Rels_concat_indexed_union_distr_l x (nsteps x)))
  apply Sets_indexed_union_included
  intro n
  exact nsteps_rt x (n + 1)

end GenericClosure

theorem rt_trans_n1 {X : Type u} [Rels.RELS X X X] [Rels.RELS_ID X] [Sets.SETS.{u,0,u} X]
    [RELS_Properties X X X] [RELS_Assoc X X X X X X] [RELS_LeftId X X]
    [RELS_RightId X X] [SETS_Properties X] (x : X) :
    Sets.included (Rels.concat (T := X) (clos_refl_trans x) x) (clos_refl_trans x) := by
  apply AUXLib.Transitive.trans (R := Sets.included) _ _ _
    (equivIncluded (Rels_concat_indexed_union_distr_r (nsteps x) x))
  apply Sets_indexed_union_included
  intro n
  have h : Sets.included x (nsteps x 1) :=
    (Sets_equiv_Sets_included _ _).mp (Rels_concat_id_r x) |>.2
  apply AUXLib.Transitive.trans (R := Sets.included) _ _ _
    ((Rels_concat_mono (R := X) (S := X) (T := X)).proper _ _
      (AUXLib.Reflexive.refl _) _ _ h)
  exact AUXLib.Transitive.trans (R := Sets.included) _ _ _
    (nstepsConcatIncluded x n 1) (nsteps_rt x (n + 1))

-- Only erase annotations on the application spine, leaving relation arguments intact.
private def closureAppSpine : Lean.Expr -> Lean.Expr
  | .mdata _ body => closureAppSpine body
  | .app fn arg => .app (closureAppSpine fn) arg
  | expr => expr

private partial def closureApplication (target : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let target <- Lean.instantiateMVars target
  let target := closureAppSpine target
  let reduced := target.headBeta
  if reduced != target then return ← closureApplication reduced
  let head := target.getAppFn
  let args := target.getAppArgs
  if head.isConstOf ``clos_refl_trans && args.size >= 5 then
    return target
  if let .fvar id := head then
    if let some value := (← id.getDecl).value? then
      return ← closureApplication (Lean.mkAppN value args)
  if let .letE _ _ value body _ := head then
    return ← closureApplication (Lean.mkAppN (body.instantiate1 value) args)
  if let some next <- Lean.Meta.unfoldDefinition? target then
    if next != target then return ← closureApplication next
  throwError "expected a reflexive-transitive closure application"

private def closureComposition (rule : Lean.Name) : Lean.Elab.Tactic.TacticM Unit := do
  let goal <- Lean.Elab.Tactic.getMainGoal
  goal.withContext do
    let closure <- closureApplication (← goal.getType)
    let relation := closure.getAppArgs[4]!
    let proof <- Lean.Meta.mkAppM rule #[relation]
    Lean.Elab.Tactic.liftMetaTactic fun g => g.apply proof
  Lean.Elab.Tactic.evalTactic (← `(tactic| sets_unfold))

elab "transitivity_1n_General" : tactic => closureComposition ``rt_trans_1n
elab "transitivity_n1_General" : tactic => closureComposition ``rt_trans_n1

private def splitClosureConjunction (triple : Bool) : Lean.Elab.Tactic.TacticM Unit := do
  let t <- Lean.Elab.Tactic.getMainTarget
  unless t.isAppOfArity ``And 2 do throwError "expected a conjunction after closure witnesses"
  if triple then
    unless t.getAppArgs[1]!.isAppOfArity ``And 2 do
      throwError "expected three conjuncts after closure witnesses"
    Lean.Elab.Tactic.evalTactic (← `(tactic| refine And.intro ?_ (And.intro ?_ ?_)))
  else
    Lean.Elab.Tactic.evalTactic (← `(tactic| constructor))

syntax "transitivity_1n" colGt term:max : tactic
syntax "transitivity_1n" colGt term:max colGt term:max colGt term:max : tactic
syntax "transitivity_n1" colGt term:max : tactic
syntax "transitivity_n1" colGt term:max colGt term:max colGt term:max : tactic

elab_rules : tactic
  | `(tactic| transitivity_1n $x:term) => do
      closureComposition ``rt_trans_1n
      Lean.Elab.Tactic.evalTactic (← `(tactic| refine Exists.intro $x ?_))
      splitClosureConjunction false
  | `(tactic| transitivity_1n $x:term $y1:term $y2:term) => do
      closureComposition ``rt_trans_1n
      Lean.Elab.Tactic.evalTactic (← `(tactic| refine Exists.intro $x (Exists.intro $y1 (Exists.intro $y2 ?_))))
      splitClosureConjunction true
  | `(tactic| transitivity_n1 $x:term) => do
      closureComposition ``rt_trans_n1
      Lean.Elab.Tactic.evalTactic (← `(tactic| refine Exists.intro $x ?_))
      splitClosureConjunction false
  | `(tactic| transitivity_n1 $x:term $y1:term $y2:term) => do
      closureComposition ``rt_trans_n1
      Lean.Elab.Tactic.evalTactic (← `(tactic| refine Exists.intro $x (Exists.intro $y1 (Exists.intro $y2 ?_))))
      splitClosureConjunction true

instance rt2_refl_ins (A : Type a) (R : A -> A -> Prop) :
    AUXLib.Reflexive (clos_refl_trans R) where
  refl x := ⟨0, rfl⟩

theorem nsteps_rel_add (A : Type a) (R : A -> A -> Prop)
    (n m : Nat) {x y z : A} :
    nsteps R n x y -> nsteps R m y z -> nsteps R (n + m) x z := by
  intro hn hm
  induction n generalizing x with
  | zero =>
      simp only [nsteps] at hn
      subst y
      simpa using hm
  | succ n ih =>
      rcases hn with ⟨q, hxq, hqy⟩
      simp only [Nat.succ_add, nsteps]
      exact ⟨q, hxq, ih hqy⟩

instance rt2_trans_ins (A : Type a) (R : A -> A -> Prop) :
    AUXLib.Transitive (clos_refl_trans R) where
  trans x y z hxy hyz := by
    rcases hxy with ⟨n, hn⟩
    rcases hyz with ⟨m, hm⟩
    exact ⟨n + m, nsteps_rel_add A R n m hn hm⟩

theorem clos_refl_trans_cases (A : Type a) (R : A -> A -> Prop) {x z : A}
    (h : clos_refl_trans R x z) :
    x = z \/ exists y, R x y /\ clos_refl_trans R y z := by
  rcases h with ⟨n, hn⟩
  cases n with
  | zero => exact Or.inl hn
  | succ n =>
      rcases hn with ⟨y, hxy, hyz⟩
      exact Or.inr ⟨y, hxy, ⟨n, hyz⟩⟩

def clos_refl_trans_cons {A : Type a} {R : A -> A -> Prop}
    {x y z : A} (hxy : R x y) (hyz : clos_refl_trans R y z) :
    clos_refl_trans R x z :=
  match hyz with
  | ⟨n, hn⟩ => ⟨n + 1, y, hxy, hn⟩

@[elab_as_elim]
theorem clos_refl_trans_induction_1n {A : Type a} {R : A -> A -> Prop}
    {motive : forall x z, clos_refl_trans R x z -> Prop}
    {x z : A} (h : clos_refl_trans R x z)
    (hrefl : forall x, motive x x ⟨0, rfl⟩)
    (hstep : forall x y z (hxy : R x y) (hyz : clos_refl_trans R y z),
      motive y z hyz -> motive x z (clos_refl_trans_cons hxy hyz)) :
    motive x z h := by
  rcases h with ⟨n, hn⟩
  induction n generalizing x with
  | zero =>
      simp only [nsteps] at hn
      subst z
      exact hrefl x
  | succ n ih =>
      simp only [nsteps] at hn
      rcases hn with ⟨y, hxy, hyz⟩
      exact hstep x y z hxy ⟨n, hyz⟩ (ih hyz)

private theorem nsteps_succ_last (A : Type a) (R : A -> A -> Prop)
    (n : Nat) {x z : A} (h : nsteps R (n + 1) x z) :
    exists y, nsteps R n x y /\ R y z := by
  induction n generalizing x with
  | zero =>
      simp only [nsteps] at h
      rcases h with ⟨y, hxy, rfl⟩
      exact ⟨x, rfl, hxy⟩
  | succ n ih =>
      simp only [nsteps] at h
      rcases h with ⟨q, hxq, hqz⟩
      rcases ih hqz with ⟨y, hqy, hyz⟩
      exact ⟨y, ⟨q, hxq, hqy⟩, hyz⟩

def clos_refl_trans_snoc {A : Type a} {R : A -> A -> Prop}
    {x y z : A} (hxy : clos_refl_trans R x y) (hyz : R y z) :
    clos_refl_trans R x z :=
  match hxy with
  | ⟨n, hn⟩ =>
      ⟨n + 1, nsteps_rel_add A R n 1 hn ⟨z, hyz, rfl⟩⟩

@[elab_as_elim]
theorem clos_refl_trans_induction_n1 {A : Type a} {R : A -> A -> Prop}
    {motive : forall x z, clos_refl_trans R x z -> Prop}
    {x z : A} (h : clos_refl_trans R x z)
    (hrefl : forall x, motive x x ⟨0, rfl⟩)
    (hstep : forall x y z (hxy : clos_refl_trans R x y) (hyz : R y z),
      motive x y hxy -> motive x z (clos_refl_trans_snoc hxy hyz)) :
    motive x z h := by
  rcases h with ⟨n, hn⟩
  induction n generalizing z with
  | zero =>
      simp only [nsteps] at hn
      subst z
      exact hrefl x
  | succ n ih =>
      rcases nsteps_succ_last A R n hn with ⟨y, hxy, hyz⟩
      have result := hstep x y z ⟨n, hxy⟩ hyz (ih hxy)
      have heq : clos_refl_trans_snoc ⟨n, hxy⟩ hyz = ⟨n + 1, hn⟩ :=
        Subsingleton.elim _ _
      exact heq ▸ result

private structure PreparedClosureInduction where
  binders : Array Lean.FVarId
  proof : Lean.FVarId

private def prepareClosureInduction (h : Lean.Syntax) :
    Lean.Elab.Tactic.TacticM PreparedClosureInduction := do
  let goal <- Lean.Elab.Tactic.getMainGoal
  let hId <- Lean.Elab.Tactic.getFVarId h
  goal.withContext do
    let hType <- closureApplication (← Lean.Meta.inferType (Lean.mkFVar hId))
    let args := hType.getAppArgs
    unless args.size == 7 do
      Lean.Elab.throwAbortTactic
    let endpointState := Lean.collectFVars (Lean.collectFVars {} args[args.size - 2]!)
      args[args.size - 1]!
    let (reverted, revertedGoal) <- goal.revert endpointState.fvarIds true
    let mut introCount := 0
    for fvarId in reverted do
      introCount := introCount + 1
      if fvarId == hId then
        break
    if introCount == 0 || introCount > reverted.size then
      Lean.Elab.throwAbortTactic
    let freshHName <- Lean.mkFreshUserName `_closure_h
    let mut names : List Lean.Name := []
    for fvarId in reverted.take introCount do
      let name <- if fvarId == hId then pure freshHName else pure (← fvarId.getDecl).userName
      names := names ++ [name]
    let (introduced, preparedGoal) <- revertedGoal.introN introCount names
    let proof := introduced[introCount - 1]!
    let preparedGoal <- preparedGoal.withContext do
      let proofDecl <- proof.getDecl
      let mut needed := Lean.collectFVars {} proofDecl.type
      if let some value := proofDecl.value? then
        needed := Lean.collectFVars needed value
      let declarations := (← Lean.getLCtx).foldl (init := #[]) fun acc decl => acc.push decl
      for decl in declarations.reverse do
        if needed.fvarSet.contains decl.fvarId then
          needed := Lean.collectFVars needed decl.type
          if let some value := decl.value? then
            needed := Lean.collectFVars needed value
      -- Preconditions that preceded the selected proof belong in the motive,
      -- just like dependent hypotheses that followed it in the original context.
      let generalize := introduced.filter fun id => id != proof && !needed.fvarSet.contains id
      let (_, next) <- preparedGoal.revert generalize true
      return next
    Lean.Elab.Tactic.replaceMainGoal [preparedGoal]
    return ⟨introduced, proof⟩

private def applyClosureInduction (prepared : PreparedClosureInduction)
    (eliminatorName : Lean.Name) :
    Lean.Elab.Tactic.TacticM Unit := do
  let goal <- Lean.Elab.Tactic.getMainGoal
  goal.withContext do
    let hExpr := Lean.mkFVar prepared.proof
    let hType <- closureApplication (← Lean.Meta.inferType hExpr)
    let args := hType.getAppArgs
    unless args.size == 7 do
      Lean.Elab.throwAbortTactic
    let relation := args[args.size - 3]!
    let x := args[args.size - 2]!
    let z := args[args.size - 1]!
    let stateType <- Lean.Meta.inferType x
    let target <- goal.getType
    let motive <- Lean.Meta.withLocalDeclD `x stateType fun a =>
      Lean.Meta.withLocalDeclD `z stateType fun b => do
        let closure <- Lean.Meta.mkAppM ``clos_refl_trans #[relation, a, b]
        Lean.Meta.withLocalDeclD `h closure fun hp =>
          Lean.Meta.mkLambdaFVars #[a, b, hp]
            (target.replace fun e =>
              if e == x then some a
              else if e == z then some b
              else if e == hExpr then some hp
              else none)
    let eliminator <- Lean.Meta.mkAppOptM eliminatorName
      #[some stateType, some relation, some motive, some x, some z, some hExpr]
    let goals <- goal.apply eliminator
    Lean.Elab.Tactic.replaceMainGoal (← goals.mapM fun next => next.tryClearMany prepared.binders)

syntax "induction_1n" ident : tactic
syntax "induction_n1" ident : tactic

elab_rules : tactic
  | `(tactic| induction_1n $h:ident) => Lean.Elab.Tactic.focus do
      let prepared <- prepareClosureInduction h
      applyClosureInduction prepared ``clos_refl_trans_induction_1n
      Lean.Elab.Tactic.evalTactic (← `(tactic| all_goals intros))
  | `(tactic| induction_n1 $h:ident) => Lean.Elab.Tactic.focus do
      let prepared <- prepareClosureInduction h
      applyClosureInduction prepared ``clos_refl_trans_induction_n1
      Lean.Elab.Tactic.evalTactic (← `(tactic| all_goals intros))

namespace NatFuncConn

def natfunc_cons {A : Type u} (a : A) (l : Nat → A) : Nat → A
  | 0 => a
  | n + 1 => l n

def natfunc_app {A : Type u} : List A → (Nat → A) → Nat → A
  | [], l2 => l2
  | x :: xs, l2 => natfunc_cons x (natfunc_app xs l2)

theorem app_natfunc_app {A : Type u} (l1 l2 : List A) (l3 : Nat → A) :
    natfunc_app l1 (natfunc_app l2 l3) = natfunc_app (l1 ++ l2) l3 := by
  induction l1 with
  | nil => rfl
  | cons x xs ih => exact congrArg (natfunc_cons x) ih

theorem natfunc_app_nil_l {A : Type u} (l : Nat → A) : natfunc_app [] l = l := rfl

instance natfunc_ACC (A : Type u) : Rels.ACCUM (List A) (Nat → A) (Nat → A) := ⟨natfunc_app⟩
instance natfunc_ACC_Nil (A : Type u) : Rels.ACCUM_NIL (List A) := ⟨[]⟩
instance natfunc_ACC_LeftId (A : Type u) : ACCUM_LeftId (List A) (Nat → A) := ⟨natfunc_app_nil_l⟩
instance natfunc_ACC_Assoc (A : Type u) :
    ACCUM_Assoc (List A) (List A) (Nat → A) (List A) (Nat → A) (Nat → A) :=
  ⟨fun x y z => (app_natfunc_app x y z).symm⟩

end NatFuncConn

namespace Streams

/-- A productive infinite stream, observed at any finite index. -/
structure Stream (A : Type u) where
  get : Nat → A

def Cons {A : Type u} (a : A) (s : Stream A) : Stream A := ⟨NatFuncConn.natfunc_cons a s.get⟩

end Streams

namespace StreamConn
open Streams

def stream_app {A : Type u} : List A → Streams.Stream A → Streams.Stream A
  | [], l2 => l2
  | x :: xs, l2 => Cons x (stream_app xs l2)

theorem app_stream_app {A : Type u} (l1 l2 : List A) (l3 : Streams.Stream A) :
    stream_app l1 (stream_app l2 l3) = stream_app (l1 ++ l2) l3 := by
  induction l1 with
  | nil => rfl
  | cons x xs ih => exact congrArg (Cons x) ih

theorem stream_app_nil_l {A : Type u} (l : Streams.Stream A) : stream_app [] l = l := rfl

instance stream_ACC (A : Type u) : Rels.ACCUM (List A) (Streams.Stream A) (Streams.Stream A) := ⟨stream_app⟩
instance stream_ACC_Nil (A : Type u) : Rels.ACCUM_NIL (List A) := ⟨[]⟩
instance stream_ACC_LeftId (A : Type u) : ACCUM_LeftId (List A) (Streams.Stream A) := ⟨stream_app_nil_l⟩
instance stream_ACC_Assoc (A : Type u) :
    ACCUM_Assoc (List A) (List A) (Streams.Stream A) (List A) (Streams.Stream A) (Streams.Stream A) :=
  ⟨fun x y z => (app_stream_app x y z).symm⟩

end StreamConn
