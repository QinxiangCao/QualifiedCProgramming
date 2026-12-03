import SetsClass.Compatibility.BinaryTree
import AUXLib.SetoidRewrite

set_option warningAsError true
open AUXLib.BinaryTree
open KEY_NOTAIION_SIG
open scoped SetsNotation

universe u v
variable {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N)

example : Empty K = (Sets.empty : K.t → Prop) := rfl
example (s t : K.t → Prop) : Union K s t = Sets.union s t := rfl
example (s t : K.t → Prop) : Intersect K s t = Sets.intersect s t := rfl
example (s t : K.t → Prop) : SetEquiv K s t = Sets.equiv s t := rfl
example (s : K.t → Prop) (ss : List (K.t → Prop)) :
    keys_union K (s :: ss) = s ∪ keys_union K ss := rfl
example (ss tt : List (K.t → Prop)) :
    keys_union K (ss ++ tt) ≃ₛ keys_union K ss ∪ keys_union K tt := keys_union_app K ss tt

example : True := by
  fail_if_success have : AUXLib.Proper (AUXLib.respectful (Sets.equiv : (K.t → Prop) → _)
    (AUXLib.respectful Sets.equiv Iff)) (keys_keys_lt K) := inferInstance
  trivial

section OptIn
open scoped SetsClass.BinaryTreeKeyScope
example (s s' t : K.t → Prop) (h : s ≃ₛ s') (h' : keys_keys_lt K s t) : keys_keys_lt K s' t := by
  rel_rw [← h]
  exact h'

example (s t t' : K.t → Prop) (h : t ≃ₛ t') (h' : keys_keys_lt K s t) : keys_keys_lt K s t' := by
  rel_rw [h] at h'
  exact h'
example (x x' : K.t) (h : K.eq x x') :
    Sets_singleton_setoid K x ≃ₛ Sets_singleton_setoid K x' := by
  rel_rw [h]
  exact fun _ => Iff.rfl
example (x : K.t) (s s' : K.t → Prop) (h : s ≃ₛ s') (h' : key_keys_lt K x s) : key_keys_lt K x s' := by
  rel_rw [← h]
  exact h'
example (x : K.t) (s s' : K.t → Prop) (h : s ≃ₛ s') (h' : keys_key_lt K s x) : keys_key_lt K s' x := by
  rel_rw [← h]
  exact h'

-- The Sets operation dictionaries carry two independent auxiliary universes.
example (s t : K.t → Prop) :
    SetEquiv K s t = SetsClass.BinaryTreeKeyScope.PredicateEquiv.{u,v,3,2} K s t := rfl
example : AUXLib.Proper
    (AUXLib.respectful (SetsClass.BinaryTreeKeyScope.PredicateEquiv.{u,v,3,2} K)
      (AUXLib.respectful (SetsClass.BinaryTreeKeyScope.PredicateEquiv.{u,v,3,2} K) Iff))
    (keys_keys_lt K) := inferInstance
example (s s' t : K.t → Prop)
    (h : SetsClass.BinaryTreeKeyScope.PredicateEquiv.{u,v,3,2} K s s')
    (h' : keys_keys_lt K s t) : keys_keys_lt K s' t := by
  rel_rw [← h]
  exact h'
example (x x' : K.t) (s : K.t → Prop) (h : K.eq x x') (h' : key_keys_lt K x s) :
    key_keys_lt K x' s := by
  rel_rw [← h]
  exact h'
example (x x' : K.t) (s : K.t → Prop) (h : K.eq x x') (h' : keys_key_lt K s x) :
    keys_key_lt K s x' := by
  rel_rw [← h]
  exact h'
example (s s' t r : K.t → Prop) (h : s ≃ₛ s')
    (hp : keys_keys_lt K (s ∪ r) t) : keys_keys_lt K (s' ∪ r) t := by
  rel_rw [h] at hp
  exact hp
example (x x' : K.t) (s t r : K.t → Prop) (h : K.eq x x')
    (hp : keys_keys_lt K ((Sets_singleton_setoid K x ∪ s) ∪ r) t) :
    keys_keys_lt K ((Sets_singleton_setoid K x' ∪ s) ∪ r) t := by
  rel_rw [← h]
  exact hp
end OptIn

example : True := by
  fail_if_success have : AUXLib.Proper (AUXLib.respectful (Sets.equiv : (K.t → Prop) → _)
    (AUXLib.respectful Sets.equiv Iff)) (keys_keys_lt K) := inferInstance
  trivial

#print axioms SetsClass.BinaryTreeKeyScope.sets_congr
