import AUXLib.BinaryTree.Key
import AUXLib.SetoidRewrite
import AUXLibBinaryTreeKeyAPI

set_option warningAsError true

open AUXLib AUXLib.BinaryTree
namespace AUXLibBinaryTreeKeyTests

universe u v

def rankOrder (A : Type u) (rank : A → Nat) : CoqOrders.OrderedTypeFull where
  t := A
  eq x y := rank x = rank y
  eq_equiv := ⟨fun _ => rfl, fun _ _ => Eq.symm, fun _ _ _ => Eq.trans⟩
  lt x y := rank x < rank y
  lt_strorder := ⟨fun _ => Nat.lt_irrefl _, fun _ _ _ => Nat.lt_trans⟩
  lt_compat := ⟨fun _ _ h _ _ h' => by change _ = _ at h h'; rw [h, h']⟩
  compare x y := if rank x < rank y then .lt else if rank y < rank x then .gt else .eq
  compare_spec x y := by
    split
    · exact .CompLt _ _ (by assumption)
    · split
      · exact .CompGt _ _ (by assumption)
      · exact .CompEq _ _ (by omega)
  eq_dec x y := inferInstanceAs (Decidable (rank x = rank y))
  le x y := rank x ≤ rank y
  le_lteq _ _ := by omega

def node : NODE_SIG := ⟨Nat × Bool⟩
def key : KEY_SIG node := KEY_SIG.ofOrder node (rankOrder (Nat × Bool) Prod.fst) id

def highNode : NODE_SIG.{2} := ⟨ULift.{2} Nat⟩
def highKey : KEY_SIG.{2, 3} highNode :=
  KEY_SIG.ofOrder highNode (rankOrder (Nat × ULift.{3} Bool) Prod.fst) (fun n => (n.down, ⟨false⟩))

example : key.eq (2, false) (2, true) := rfl
example : (2, false) ≠ (2, true) := by decide
example : key.compare (2, false) (2, true) = .eq := rfl
example : key.compare (1, true) (2, false) = .lt := rfl
example : key.compare (2, false) (1, true) = .gt := rfl
example : highKey.eq (3, ⟨false⟩) (3, ⟨true⟩) := rfl

private def decisionTag {N : NODE_SIG.{u}} (K : KEY_SIG.{u, v} N) (x y : K.t) : Nat :=
  match K.dec x y with
  | .inleft (.left _) => 0
  | .inleft (.right _) => 1
  | .inright _ => 2

example : decisionTag key (0, false) (1, true) = 0 := rfl
example : decisionTag key (1, true) (0, false) = 1 := rfl
example : decisionTag key (1, true) (1, false) = 2 := rfl

private def comparisonTag : CoqOrders.comparison → Nat
  | CoqOrders.Eq => 0
  | CoqOrders.Lt => 1
  | CoqOrders.Gt => 2
example : [comparisonTag .eq, comparisonTag .lt, comparisonTag .gt] = [0,1,2] := rfl

example {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) :
    KEY_SIG.mk K.t K.eq K.eq_equiv K.lt K.lt_strorder K.lt_compat K.compare
      K.compare_spec K.eq_dec K.le K.le_lteq K.lt_total K.of_node = K := by
  cases K
  rfl

private def bit {P : Prop} : Decidable P → Bool
  | .isTrue _ => true
  | .isFalse _ => false
private def side {P Q : Prop} : Sumbool P Q → Bool
  | .left _ => true
  | .right _ => false

private def branches (x y : key.t) : List Bool :=
  [bit (key.lt_dec x y), bit (key.le_dec x y), bit (key.gt_dec x y), bit (key.ge_dec x y),
   side (key.lt_ge_dec x y), side (key.lt_le_dec x y), side (key.le_gt_dec x y),
   side (key.gt_le_dec x y), side (key.ge_lt_dec x y)]
example : branches (0, false) (1, true) = [true,true,false,false,true,true,true,false,false] := rfl
example : branches (1, true) (0, false) = [false,false,true,true,false,false,false,true,true] := rfl
example : branches (1, true) (1, false) = [false,true,false,true,false,false,true,false,true] := rfl

namespace SetTests
open KEY_NOTAIION_SIG
variable {N : NODE_SIG.{u}} (K : KEY_SIG.{u, v} N)

example : keys_union K [] = (fun _ => False) := rfl
example (s : K.t → Prop) (ss : List (K.t → Prop)) :
    keys_union K (s :: ss) = (fun x => s x ∨ keys_union K ss x) := rfl
example (ss : List (K.t → Prop)) (x : K.t) :
    keys_union K ss x ↔ ∃ s, AUXLib.In s ss ∧ s x := keys_union_iff K ss x
example : keys_list_lt K [] := True.intro
example (s : K.t → Prop) : keys_list_lt K [s] := ⟨keys_keys_lt_empty_set K s, True.intro⟩
example : ¬keys_list_lt key [Sets_singleton_setoid key (1, false), Sets_singleton_setoid key (1, true)] := by
  intro h
  have hlt := (key_key_lt_iff key _ _).mpr ((keys_list_lt_len_2 key _ _).mp h)
  exact key.lt_strorder.irrefl (1, false) hlt

example : keys_list_lt highKey [Sets_singleton_setoid highKey (0, ⟨false⟩),
    Sets_singleton_setoid highKey (1, ⟨true⟩)] :=
  (keys_list_lt_len_2 highKey _ _).mpr ((key_key_lt_iff highKey _ _).mp (by change (0 : Nat) < 1; decide))

example : True := by
  fail_if_success have : Proper (SetEquiv K ==> SetEquiv K ==> Iff) (keys_keys_lt K) := inferInstance
  trivial

section LocalInstances
attribute [local instance] Sets_singleton_setoid_congr keys_keys_lt_congr
  key_keys_lt_congr keys_key_lt_congr

example : Proper (K.eq ==> SetEquiv K) (Sets_singleton_setoid K) := inferInstance
example : Proper (SetEquiv K ==> SetEquiv K ==> Iff) (keys_keys_lt K) := inferInstance
example : Proper (K.eq ==> SetEquiv K ==> Iff) (key_keys_lt K) := inferInstance
example : Proper (SetEquiv K ==> K.eq ==> Iff) (keys_key_lt K) := inferInstance

example (x x' : K.t) (h : K.eq x x') (s : K.t → Prop) (h' : key_keys_lt K x s) : key_keys_lt K x' s := by
  rel_rw [← h]
  exact h'

example (s s' t : K.t → Prop) (h : SetEquiv K s s') (h' : keys_keys_lt K s t) : keys_keys_lt K s' t := by
  rel_rw [← h]
  exact h'

example (s t : K.t → Prop) (k : K.t) (h : keys_key_lt K s k) (h' : key_keys_lt K k t) :
    keys_keys_lt K s t := by
  unfold keys_key_lt at h
  unfold key_keys_lt at h'
  unfold keys_keys_lt
  intro x y hx hy
  have hxk := h x hx
  have hky := h' y hy
  key_order K

end LocalInstances
end SetTests

namespace NotationTests
variable {N : NODE_SIG.{u}} (K : KEY_SIG.{u, v} N) (V : VALUE_SIG.{u, v} N)
binary_tree_key_notation K
binary_tree_value_notation V

example (n : N.t) : n.(key) = K.of_node n := rfl
example (n : N.t) : n.(val) = V.of_node n := rfl
example (x y : K.t) : (x == y) = K.eq x y := rfl
example (x y : K.t) : (x ~= y) = ¬K.eq x y := rfl
example (x y : K.t) : (x ?= y) = K.compare x y := rfl
example (x y : K.t) : (x > y) = K.lt y x := rfl
example (x y : K.t) : (x >= y) = K.le y x := rfl
example (x y z : K.t) : (x < y < z) = (K.lt x y ∧ K.lt y z) := rfl
example (x y z : K.t) : (x <= y <= z) = (K.le x y ∧ K.le y z) := rfl
example (x y z : K.t) : (x < y <= z) = (K.lt x y ∧ K.le y z) := rfl
example (x y z : K.t) : (x <= y < z) = (K.le x y ∧ K.lt y z) := rfl
example (x : K.t) (s : K.t → Prop) : (x -<= s) = KEY_NOTAIION_SIG.key_keys_lt K x s := rfl
example (x : K.t) (s : K.t → Prop) : (s =<- x) = KEY_NOTAIION_SIG.keys_key_lt K s x := rfl
example (s t : K.t → Prop) : (s =<= t) = KEY_NOTAIION_SIG.keys_keys_lt K s t := rfl

example (x y z : K.t) (h : x <= y) (h' : y < z) : x < z := by key_order K
example (x y : K.t) : x == y ↔ ¬x < y ∧ ¬y < x := by key_iorder K
end NotationTests

example : (1 < 2) = (Nat.lt 1 2) := rfl
example : (1 == 2) = false := rfl

namespace OrderTests
variable (O : CoqOrders.OrderedTypeFull.{u}) (x y z : O.t)

example : O.lt x y → ¬O.eq x y := by ordered_type_order O
example : O.lt x y → O.eq y z → O.lt x z := by ordered_type_order O
example : O.eq x y → O.lt y z → O.lt x z := by ordered_type_order O
example : O.le x y → O.eq y z → O.le x z := by ordered_type_order O
example : O.eq x y → O.le y z → O.le x z := by ordered_type_order O
example : ¬O.eq x y → O.eq y z → ¬O.eq x z := by ordered_type_order O
example : O.eq x y → ¬O.eq y z → ¬O.eq x z := by ordered_type_order O
example : O.le x y → O.lt y z → O.lt x z := by ordered_type_order O
example : O.lt x y → O.le y z → O.lt x z := by ordered_type_order O
example : O.le x y → O.le y z → O.le x z := by ordered_type_order O
example : O.le x y → O.le y x → O.eq x y := by ordered_type_order O
example : O.le x y → ¬O.eq x y → O.lt x y := by ordered_type_order O
example : ¬O.eq x y → ¬O.eq y x := by ordered_type_order O
example : O.lt x y → O.le x y := by ordered_type_order O
example : O.lt y x → ¬O.eq x y := by ordered_type_order O
example : O.eq x y → ¬O.lt x y := by ordered_type_order O
example : O.eq x y → ¬O.lt y x := by ordered_type_order O
example : O.lt x y → ¬O.lt y x := by ordered_type_order O
example : O.eq x y ↔ ¬O.lt x y ∧ ¬O.lt y x := by ordered_type_iorder O
example : O.compare x y = .lt → O.le y z → O.lt x z := by ordered_type_order O
example : True := by
  fail_if_success have : x = y := by ordered_type_order O
  fail_if_success have : O.lt x y := by ordered_type_order O
  trivial
example (h : O.lt x y) : O.lt x y ∧ True := by
  constructor
  · ordered_type_order O
  · trivial
example (P : Prop) : O.eq x x ∧ (P → P) := by
  constructor
  ordered_type_order O
  guard_target = P → P
  intro h; exact h

example : O.eq x x ∧ True := by
  constructor
  ordered_type_iorder O
  guard_target = True
  trivial

example : O.eq x x ∧ O.lt x y → O.lt x y := by
  fail_if_success have : O.lt x y := by ordered_type_order O
  ordered_type_order O

example (a b c d e f g h i j k l m n o p q : O.t) :
    O.le a b → O.le b c → O.le c d → O.le d e → O.le e f → O.le f g → O.le g h →
    O.lt h i → O.le i j → O.le j k → O.le k l → O.le l m → O.le m n → O.le n o →
    O.le o p → O.le p q → O.lt a q := by ordered_type_order O

example (h : O.lt x y) (h' : O.le y z) : O.lt x z := by
  let R := O.lt
  let P := R x y
  change P at h
  change (fun a b => O.le a b) y z at h'
  ordered_type_order O

open Lean Meta Elab Tactic in
elab "key_test_metadata " hyp:ident " at " mode:num : tactic => withMainContext do
  let h ← getFVarId hyp
  let type ← inferType (.fvar h)
  let .app (.app rel x) y := type | throwError "expected binary relation"
  let decorated := match mode.getNat with
    | 0 => mkMData {} type
    | 1 => mkApp2 (mkMData {} rel) x y
    | _ => mkApp (mkMData {} (mkApp rel x)) y
  replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq h decorated]

example (h : O.lt x y) (h' : O.le y z) (hn : ¬O.lt x z) : False := by
  key_test_metadata h at 0
  aux_order_close O
example (h : O.lt x y) (h' : O.le y z) (hn : ¬O.lt x z) : False := by
  key_test_metadata h at 1
  aux_order_close O
example (h : O.lt x y) (h' : O.le y z) (hn : ¬O.lt x z) : False := by
  key_test_metadata h at 2
  aux_order_close O

end OrderTests

#print axioms KEY_NOTAIION_SIG.keys_list_lt_replace_sublist
#print axioms CoqOrders.OrderedTypeFullFacts.compare_antisym
#print axioms CoqOrders.OrderedTypeFullDecFacts.dec
end AUXLibBinaryTreeKeyTests
