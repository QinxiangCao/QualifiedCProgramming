import SetsClass.SetsClass

universe a b r s t p q i j

-- These carriers have no concrete Sets implementation to fall back to.
example {A : Type a} {S : Type s} [Sets.SETS.{s,i,j} S] :
    Rels.PRE_RELS A (A -> Prop) S S := inferInstance

example {S : Type s} [Sets.SETS.{s,0,s} S] :
    Rels.PRE_RELS Unit (Unit -> Prop) S S := inferInstance

example {A : Type a} {S : Type s} [sets : Sets.SETS.{s,i,j} S]
    (X : A -> Prop) (Y : S) (a : A) :
    (@Prop_PRE_RELS A S sets).concat_aux X Y a =
      Sets.intersect (Sets.test1 X a) Y := rfl

section Lift

variable {I1 I2 : Type p} {I : Type q} {A : Type a}
  {R : Type r} {S : Type s} {T : Type t}
  [rel : Rels.PRE_RELS A R S T] [acc : Rels.ACCUM I1 I2 I]
  [sets : Sets.SETS.{t,p,j} T]

example : Rels.PRE_RELS A (I1 -> R) (I2 -> S) (I -> T) := inferInstance

example (X : I1 -> R) (Y : I2 -> S) (a : A) (idx : I) :
    (@lift_PRE_RELS I1 I2 I A R S T rel acc sets).concat_aux X Y a idx =
      Sets.indexed_union (fun i2 => Sets.indexed_union (fun i1 =>
        Sets.intersect (Sets.prop_inj (Rels.app i1 i2 = idx))
          (Rels.concat_aux (X i1) (Y i2) a))) := rfl

end Lift

section LiftId

variable {I : Type p} {A : Type a} {T : Type t}
  [rid : Rels.PRE_RELS_ID A T] [nil : Rels.ACCUM_NIL I]
  [sets : Sets.SETS.{t,i,j} T]

example : Rels.PRE_RELS_ID A (I -> T) := inferInstance
example (a : A) (idx : I) :
    (@lift_PRE_RELS_ID I A T rid nil sets).id_aux a idx =
      Sets.intersect (Sets.prop_inj (idx = Rels.nil)) (Rels.id_aux a) := rfl

end LiftId

example {B : Type b} {A : Type a} {R : Type r} {S : Type s} {T : Type t}
    [rel : Rels.PRE_RELS A R S T] [sets : Sets.SETS.{t,a,j} T] :
    Rels.RELS (B -> R) (A -> S) (B -> T) := inferInstance

example {B : Type b} {A : Type a} {R : Type r} {S : Type s} {T : Type t}
    [rel : Rels.PRE_RELS A R S T] [sets : Sets.SETS.{t,a,j} T]
    (X : B -> R) (Y : A -> S) (b : B) :
    (@Derived_RELS B A R S T rel sets).concat X Y b =
      Sets.indexed_union (fun a => Rels.concat_aux (X b) (Y a) a) := rfl

section DerivedId

variable {A : Type a} {T : Type t} [rid : Rels.PRE_RELS_ID A T]
  [sets : Sets.SETS.{t,i,j} T]

example : Rels.RELS_ID (A -> T) := inferInstance
example : Rels.RELS_TEST (A -> Prop) (A -> T) := inferInstance
example : (@Derived_RELS_ID A T rid sets).id = Rels.id_aux := rfl
example (X : A -> Prop) : (@Derived_RELS_TEST A T rid sets).test X =
    Sets.filter1 X Rels.id := rfl

end DerivedId

section Laws

variable {X : Type a} {Y : Type b} (sets : Sets.SETS.{b,i,j} Y)
  (rl : Rels.RELS X Y Y) (rr : Rels.RELS Y X Y) (rid : Rels.RELS_ID X)

example (law : ∀ y, @Sets.equiv Y sets (@Rels.concat X Y Y rl (@Rels.id X rid) y) y) :
    @RELS_LeftId X Y rl rid sets := Build_RELS_LeftId X Y rl rid sets law
example (law : ∀ y, @Sets.equiv Y sets (@Rels.concat Y X Y rr y (@Rels.id X rid)) y) :
    @RELS_RightId Y X rr rid sets := Build_RELS_RightId Y X rr rid sets law

example (h : @RELS_LeftId X Y rl rid sets) : @RELS_LeftId X Y rl rid sets :=
  match h with
  | Build_RELS_LeftId _ _ _ _ _ law => Build_RELS_LeftId X Y rl rid sets law
example (h : @RELS_RightId Y X rr rid sets) : @RELS_RightId Y X rr rid sets :=
  match h with
  | Build_RELS_RightId _ _ _ _ _ law => Build_RELS_RightId Y X rr rid sets law

example (h : @RELS_LeftId X Y rl rid sets) (y : Y) :
    @Sets.equiv Y sets (@Rels.concat X Y Y rl (@Rels.id X rid) y) y := by
  cases h with
  | mk law => exact law y
example (h : @RELS_RightId Y X rr rid sets) (y : Y) :
    @Sets.equiv Y sets (@Rels.concat Y X Y rr y (@Rels.id X rid)) y := h.Rels_concat_id_r y

end Laws

section Assoc

variable {X1 : Type a} {X2 : Type b} {X3 : Type r}
  {X12 : Type s} {X23 : Type p} {X123 : Type t}
  [r12 : Rels.RELS X1 X2 X12] [r123l : Rels.RELS X12 X3 X123]
  [r23 : Rels.RELS X2 X3 X23] [r123r : Rels.RELS X1 X23 X123]
  [sets : Sets.SETS.{t,i,j} X123]

example (law : ∀ (x : X1) (y : X2) (z : X3),
    Sets.equiv (Rels.concat (T := X123) (Rels.concat (T := X12) x y) z)
      (Rels.concat (T := X123) x (Rels.concat (T := X23) y z))) :
    RELS_Assoc X1 X2 X3 X12 X23 X123 :=
  Build_RELS_Assoc X1 X2 X3 X12 X23 X123 r12 r123l r23 r123r sets law

example (h : RELS_Assoc X1 X2 X3 X12 X23 X123) : RELS_Assoc X1 X2 X3 X12 X23 X123 :=
  match h with
  | Build_RELS_Assoc _ _ _ _ _ _ _ _ _ _ _ law =>
    Build_RELS_Assoc X1 X2 X3 X12 X23 X123 r12 r123l r23 r123r sets law

example (h : RELS_Assoc X1 X2 X3 X12 X23 X123) (x : X1) (y : X2) (z : X3) :
    Sets.equiv (Rels.concat (T := X123) (Rels.concat (T := X12) x y) z)
      (Rels.concat (T := X123) x (Rels.concat (T := X23) y z)) := by
  cases h with
  | mk law => exact law x y z

end Assoc

section Closure

variable {X : Type a} [Rels.RELS X X X] [Rels.RELS_ID X] [Sets.SETS.{a,0,j} X]

example (r : X) : X := clos_refl_trans r
example (r : X) : clos_refl_trans r = Sets.indexed_union (nsteps r) := rfl
example [SETS_Properties X] (r : X) (n : Nat) :
    Sets.included (nsteps r n) (clos_refl_trans r) := nsteps_rt r n

end Closure

section LocalOverride

local instance : Sets.SETS.{0,2,1} Prop :=
  { Sets.Prop_SETS with union := fun _ _ => False }
example (P Q : Prop) : Sets.union P Q ↔ False := Iff.rfl
example (P Q : Type -> Prop) (a : Type) : Sets.union P Q a ↔ False := Iff.rfl

end LocalOverride

section ExplicitLocalOverride

local instance : Sets.SETS.{0,2,3} Prop :=
  { Sets.Prop_SETS with union := fun _ _ => False }
example (P Q : Type -> Prop) (a : Type) :
    Sets.union.{1,2,3} P Q a ↔ False := Iff.rfl

end ExplicitLocalOverride

section PolymorphicLocalOverride

local instance : Sets.SETS.{0,i,j} Prop :=
  { Sets.Prop_SETS with union := fun _ _ => False }
example (P Q : Type -> Prop) (a : Type) : Sets.union P Q a ↔ False := Iff.rfl

end PolymorphicLocalOverride

section DeferredCarrier

private class CarrierOf (G : Type a) (E : outParam (Type b)) where
  marker : G -> E -> Prop

private def onEmpty {G : Type a} {E : Type b} [CarrierOf G E]
    (_ : G) (_ : E -> Prop) : Prop := True

-- Resolving the set dictionary must not force an as-yet unknown carrier to Type 0.
example {G : Type a} {E : Type b} [CarrierOf G E] (g : G) :
    onEmpty g Sets.empty := trivial
example {G : Type a} {E : Type b} [CarrierOf G E] (g : G) :
    onEmpty g (Sets.empty.{_,2,_}) := trivial

end DeferredCarrier

#print axioms nsteps_rt
