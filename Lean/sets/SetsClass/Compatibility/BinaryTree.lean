import SetsClass.SetsClass
import AUXLib.BinaryTree.Key

/-! Opt-in SetsClass relation heads for BinaryTree.v's four local morphisms.
The bridge lives here because SetsClass already depends on AUXLib. -/

namespace SetsClass.BinaryTreeKeyScope
open AUXLib AUXLib.BinaryTree KEY_NOTAIION_SIG

universe u v i j
variable {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N)

abbrev PredicateEquiv : (K.t → Prop) → (K.t → Prop) → Prop :=
  @Sets.equiv _ (Sets.lift_SETS.{v,0,i,j} K.t Prop)

-- Canonical phantom levels avoid unconstrained output-relation metavariables.
-- Predicate equivalence at other auxiliary levels is definitionally identical.
scoped instance singleton_congr :
    Proper (K.eq ==> PredicateEquiv.{u,v,0,0} K) (Sets_singleton_setoid K) :=
  Sets_singleton_setoid_congr K

scoped instance sets_congr :
    Proper (PredicateEquiv.{u,v,0,0} K ==> PredicateEquiv.{u,v,0,0} K ==> Iff)
      (keys_keys_lt K) := keys_keys_lt_congr K

scoped instance key_sets_congr :
    Proper (K.eq ==> PredicateEquiv.{u,v,0,0} K ==> Iff) (key_keys_lt K) :=
  key_keys_lt_congr K

scoped instance sets_key_congr :
    Proper (PredicateEquiv.{u,v,0,0} K ==> K.eq ==> Iff) (keys_key_lt K) :=
  keys_key_lt_congr K

end SetsClass.BinaryTreeKeyScope
