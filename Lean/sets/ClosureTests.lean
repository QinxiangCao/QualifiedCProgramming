import SetsClass.SetsClass

#check RELS_Properties
#check RELS_Assoc
#check RELS_LeftId
#check RELS_RightId
#check Build_RELS_Properties
#check Build_RELS_Assoc
#check Build_RELS_LeftId
#check Build_RELS_RightId
#check Rels_concat_union_distr_r
#check Rels_concat_union_distr_l
#check Rels_concat_indexed_union_distr_r
#check Rels_concat_indexed_union_distr_l
#check Rels_concat_mono
#check Rels_concat_general_union_distr_r
#check Rels_concat_general_union_distr_l
#check Rels_concat_assoc
#check Rels_concat_id_l
#check Rels_concat_id_r
#check rt_trans
#check rt_trans_1n
#check rt_trans_n1

example (A : Type) : RELS_Properties (A -> A -> Prop) (A -> A -> Prop) (A -> A -> Prop) := inferInstance
example (A : Type) : RELS_LeftId (A -> A -> Prop) (A -> A -> Prop) := inferInstance
example (A : Type) : RELS_RightId (A -> A -> Prop) (A -> A -> Prop) := inferInstance
example (A : Type) : RELS_Assoc (A -> A -> Prop) (A -> A -> Prop) (A -> A -> Prop)
    (A -> A -> Prop) (A -> A -> Prop) (A -> A -> Prop) := inferInstance

example (A B C : Type) : AUXLib.Proper
    (AUXLib.respectful Sets.included (AUXLib.respectful Sets.included Sets.included))
    (@Rels.concat (A -> B -> Prop) (B -> C -> Prop) (A -> C -> Prop) inferInstance) :=
  inferInstance

-- This checks the original argument order, including the otherwise unused laws.
example (X : Type) (rel : Rels.RELS X X X) (rid : Rels.RELS_ID X) (sets : Sets.SETS X)
    (props : @RELS_Properties X X X rel sets sets sets)
    (assoc : @RELS_Assoc X X X X X X rel rel rel rel sets)
    (leftId : @RELS_LeftId X X rel rid sets)
    (rightId : @RELS_RightId X X rel rid sets) (sp : @SETS_Properties X sets) (x : X) :=
  @rt_trans_n1 X rel rid sets props assoc leftId rightId sp x

private def wrapped {A : Type} (R : A -> A -> Prop) (a b : A) := clos_refl_trans R a b

-- Run each script independently on definitionally equal goal representations.
elab "closure_test_shapes" body:tacticSeq : tactic => do
  let initial <- Lean.Elab.Tactic.saveState
  for shape in ["plain", "outer", "head", "spine", "beta", "let", "local"] do
    initial.restore
    Lean.Elab.Tactic.liftMetaTactic fun goal => goal.withContext do
      let target <- goal.getType
      let tag := Lean.KVMap.empty.insert `closure_test true
      let wrapped := match shape with
        | "outer" => Lean.mkMData tag target
        | "head" => Lean.mkAppN (Lean.mkMData tag target.getAppFn) target.getAppArgs
        | "spine" => match target with
          | .app fn arg => .app (Lean.mkMData tag fn) arg
          | _ => target
        | "beta" => .app (.lam `unused (.const ``Unit []) target .default) (.const ``Unit.unit [])
        | "let" => .letE `closure_alias (.sort .zero) target (.bvar 0) false
        | _ => target
      if shape == "local" then
        let next <- goal.define `closure_alias (.sort .zero) target
        let (alias, next) <- next.intro1
        return [← next.change (.fvar alias)]
      return [← goal.change wrapped]
    try
      Lean.Elab.Tactic.evalTactic body
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do
        throwError "script did not close every goal"
    catch ex =>
      throwError "closure representation {shape}: {ex.toMessageData}"

example {A : Type} (R : A -> A -> Prop) (a b c : A)
    (hab : R a b) (hbc : clos_refl_trans R b c) : clos_refl_trans R a c := by
  closure_test_shapes
    transitivity_1n b
    · guard_target = R a b
      exact hab
    · guard_target = clos_refl_trans R b c
      exact hbc

example {A : Type} (R : A -> A -> Prop) (a b c : A)
    (hab : clos_refl_trans R a b) (hbc : R b c) : clos_refl_trans R a c := by
  closure_test_shapes
    transitivity_n1 b
    · guard_target = clos_refl_trans R a b
      exact hab
    · guard_target = R b c
      exact hbc

example {A : Type} (R : A -> A -> Prop) (a b c : A)
    (hab : R a b) (hbc : clos_refl_trans R b c) : wrapped R a c := by
  closure_test_shapes
    transitivity_1n_General
    guard_target = ∃ z, R a z ∧ clos_refl_trans R z c
    exact ⟨b, hab, hbc⟩

example {A : Type} (R : A -> A -> Prop) (a b c : A)
    (hab : clos_refl_trans R a b) (hbc : R b c) : wrapped R a c := by
  closure_test_shapes
    transitivity_n1_General
    guard_target = ∃ z, clos_refl_trans R a z ∧ R z c
    exact ⟨b, hab, hbc⟩

private opaque opaqueTestRelation (a b : Nat) : Prop := a = b

example (a b c : Nat) (hab : opaqueTestRelation a b)
    (hbc : clos_refl_trans opaqueTestRelation b c) : clos_refl_trans opaqueTestRelation a c := by
  closure_test_shapes
    transitivity_1n b
    · guard_target = opaqueTestRelation a b
      exact hab
    · guard_target = clos_refl_trans opaqueTestRelation b c
      exact hbc

section Constructor

variable (R S T : Type) [rel : Rels.RELS R S T]
  [sr : Sets.SETS R] [ss : Sets.SETS S] [st : Sets.SETS T]

example [h : RELS_Properties R S T] : RELS_Properties R S T :=
  Build_RELS_Properties R S T rel sr ss st
    Rels_concat_union_distr_r Rels_concat_union_distr_l
    (fun I => @Rels_concat_indexed_union_distr_r R S T rel sr ss st h I)
    (fun I => @Rels_concat_indexed_union_distr_l R S T rel sr ss st h I)
    Rels_concat_mono Rels_concat_general_union_distr_r Rels_concat_general_union_distr_l

-- Named patterns must expose the constructor's explicit index-type binders.
example (h : RELS_Properties R S T) {I : Type} (xs : I -> R) (y : S) :
    Sets.equiv (Rels.concat (T := T) (Sets.indexed_union xs) y)
      (Sets.indexed_union (fun i => Rels.concat (T := T) (xs i) y)) :=
  match h with
  | Build_RELS_Properties _ _ _ _ _ _ _ _ _ indexed_r _ _ _ _ => indexed_r I xs y

example (h : RELS_Properties R S T) {I : Type} (x : R) (ys : I -> S) :
    Sets.equiv (Rels.concat (T := T) x (Sets.indexed_union ys))
      (Sets.indexed_union (fun i => Rels.concat (T := T) x (ys i))) := by
  cases h with
  | mk _ _ _ indexed_l _ _ _ => exact indexed_l x ys

-- Projection callers still omit I, unlike constructor callers.
example [RELS_Properties R S T] {I : Type} (xs : I -> R) (y : S) :
    Sets.equiv (Rels.concat (T := T) (Sets.indexed_union xs) y)
      (Sets.indexed_union (fun i => Rels.concat (T := T) (xs i) y)) :=
  Rels_concat_indexed_union_distr_r xs y

example [RELS_Properties R S T] {I : Type} (x : R) (ys : I -> S) :
    Sets.equiv (Rels.concat (T := T) x (Sets.indexed_union ys))
      (Sets.indexed_union (fun i => Rels.concat (T := T) x (ys i))) :=
  Rels_concat_indexed_union_distr_l x ys

end Constructor

example {A : Type} (R : A -> A -> Prop) (a b c : A)
    (hab : R a b) (hbc : clos_refl_trans R b c) : clos_refl_trans R a c := by
  transitivity_1n b
  · guard_target = R a b
    exact hab
  · guard_target = clos_refl_trans R b c
    exact hbc

example {A : Type} (R : A -> A -> Prop) (a b c : A)
    (hab : clos_refl_trans R a b) (hbc : R b c) : wrapped R a c := by
  transitivity_n1 b
  · guard_target = clos_refl_trans R a b
    exact hab
  · guard_target = R b c
    exact hbc

example {A : Type} (R : A -> A -> Prop) (a b : A) (hab : R a b) : wrapped R a b := by
  transitivity_1n b
  · exact hab
  · exact ⟨0, rfl⟩

example {A : Type} (R : A -> A -> Prop) (a b c : A)
    (hab : R a b) (hbc : R b c) : clos_refl_trans R a c := by
  transitivity_1n b
  · exact hab
  · transitivity_n1 b
    · exact ⟨0, rfl⟩
    · exact hbc

example (P : Prop) (h : P) : P := by
  closure_test_shapes
    fail_if_success transitivity_1n (0 : Nat)
    fail_if_success transitivity_n1 (0 : Nat)
    fail_if_success transitivity_1n_General
    fail_if_success transitivity_n1_General
    exact h

example {A : Type} (R : A -> A -> Prop) (a b : A) (h : clos_refl_trans R a b) :
    clos_refl_trans R a b := by
  fail_if_success transitivity_1n (0 : Nat)
  fail_if_success transitivity_n1 a a a
  exact h

private abbrev Trace (A : Type) := A -> List Nat -> A -> Prop

section Accumulated

variable {A : Type}
variable [props : RELS_Properties (Trace A) (Trace A) (Trace A)]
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
    · guard_target = R a xs b
      exact hab
    · guard_target = clos_refl_trans R b ys c
      exact hbc

example (R : Trace A) (a b c : A) (xs ys : List Nat)
    (hab : clos_refl_trans R a xs b) (hbc : R b ys c) :
    clos_refl_trans R a (xs ++ ys) c := by
  closure_test_shapes
    transitivity_n1 b ys xs
    · guard_target = Rels.app xs ys = xs ++ ys
      rfl
    · guard_target = clos_refl_trans R a xs b
      exact hab
    · guard_target = R b ys c
      exact hbc

end Accumulated

#print axioms rt_trans
#print axioms rt_trans_1n
#print axioms rt_trans_n1
#print axioms Build_RELS_Properties
