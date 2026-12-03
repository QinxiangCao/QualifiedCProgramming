import AUXLib.BinaryTree.Abstraction
import AUXLibBinaryTreeKeyTests

set_option warningAsError true
open AUXLib AUXLib.BinaryTree KEY_NOTAIION_SIG

namespace AUXLibBinaryTreeMapTests
open AUXLibBinaryTreeKeyTests (rankOrder key highNode highKey)
universe u v w k a

inductive NodeTree (A : Type u) where
  | empty
  | node (n : A) (left right : NodeTree A)

private def nodeRec {A : Type u} {P : NodeTree A → Sort w} (h0 : P .empty)
    (hs : ∀ n l, P l → ∀ r, P r → P (.node n l r)) : ∀ tr, P tr
  | .empty => h0
  | .node n l r => hs n l (nodeRec h0 hs l) r (nodeRec h0 hs r)

def model (N : NODE_SIG.{u}) : BIN_TREE_SIG.{u,max u v,w} N where
  t := ULift.{v} (NodeTree N.t)
  empty := ⟨.empty⟩
  make_tree := fun n l r => ⟨.node n l.down r.down⟩
  t_ind := fun P h0 hs tr => nodeRec (P := fun x => P ⟨x⟩) h0
    (fun n l hl r hr => hs n ⟨l⟩ hl ⟨r⟩ hr) tr.down
  t_rec := fun P h0 hs tr => nodeRec (P := fun x => P ⟨x⟩) h0
    (fun n l hl r hr => hs n ⟨l⟩ hl ⟨r⟩ hr) tr.down
  t_rect := fun P h0 hs tr => nodeRec (P := fun x => P ⟨x⟩) h0
    (fun n l hl r hr => hs n ⟨l⟩ hl ⟨r⟩ hr) tr.down
  t_rec_empty := fun _ _ _ => rfl
  t_rec_make_tree := fun _ _ _ _ _ _ => rfl
  t_rect_empty := fun _ _ _ => rfl
  t_rect_make_tree := fun _ _ _ _ _ _ => rfl

def val : VALUE_SIG AUXLibBinaryTreeKeyTests.node :=
  ⟨Bool, Prod.snd, fun _ _ => inferInstance⟩
def tree := model.{0,0,0} AUXLibBinaryTreeKeyTests.node
def highValue : VALUE_SIG.{2,5} highNode :=
  ⟨ULift.{5} Nat, fun n => ⟨n.down⟩, fun _ _ => inferInstance⟩
def highTree := model.{2,4,6} highNode

section Definitions
variable {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N)
example (m1 m2 : K.t → Option V.t) : MAP_SIG.equiv K V m1 m2 = (∀ k, m1 k = m2 k) := rfl
example : MAP_SIG.empty K V = (fun _ => none) := rfl
example (k : K.t) (v : V.t) : MAP_SIG.singleton K V k v =
    (fun x => @ite _ (K.eq x k) (K.eq_dec x k) (some v) none) := rfl
example (m1 m2 : K.t → Option V.t) : MAP_SIG.merge K V m1 m2 =
    (fun k => match m1 k, m2 k with
      | some v, none => some v
      | none, some v => some v
      | some v1, some v2 => @ite _ (v1 = v2) (V.eq_dec v1 v2) (some v1) none
      | _, _ => none) := rfl
example (k : K.t) (m : K.t → Option V.t) : MAP_SIG.filter_lt K V k m =
    (fun x => match K.lt_ge_dec x k with | .left _ => m x | .right _ => none) := rfl
example (k : K.t) (m : K.t → Option V.t) : MAP_SIG.filter_gt K V k m =
    (fun x => match K.gt_le_dec x k with | .left _ => m x | .right _ => none) := rfl
example (k : K.t) (v : V.t) (m : K.t → Option V.t) : MAP_SIG.insert K V k v m =
    (fun x => @ite _ (K.eq x k) (K.eq_dec x k) (some v) (m x)) := rfl
example (k : K.t) (m : K.t → Option V.t) : MAP_SIG.delete K V k m =
    (fun x => @ite _ (K.eq x k) (K.eq_dec x k) none (m x)) := rfl
example (m : K.t → Option V.t) : MAP_SIG.domain K V m =
    (fun k => match m k with | some _ => True | _ => False) := rfl
example (tr : T.t) : SearchTree.key_set T K tr =
    keys_union K (((BinaryTreeBasic.elements T tr).map K.of_node).map (Sets_singleton_setoid K)) := rfl
example (tr : T.t) : SearchTree.SearchTree T K tr =
    (T.t_rect (fun _ => ULift.{max u w} Prop) ⟨True⟩
      (fun n l hl r hr => ⟨keys_key_lt K (SearchTree.key_set T K l) (K.of_node n) ∧
        key_keys_lt K (K.of_node n) (SearchTree.key_set T K r) ∧ hl.down ∧ hr.down⟩) tr).down := rfl
example (tr : T.t) (k : K.t) (v : V.t) : Abstraction.tree_kv T K V tr k v =
    (∃ n, BinaryTreeBasic.In T n tr ∧ K.eq k (K.of_node n) ∧ v = V.of_node n) := rfl
example (tr : T.t) (m : K.t → Option V.t) : Abstraction.Abs T K V tr m =
    (∀ k v, m k = some v ↔ Abstraction.tree_kv T K V tr k v) := rfl

example : True := by
  fail_if_success have : Proper (SetEquiv K ==> SetEquiv K ==> Iff) (keys_keys_lt K) := inferInstance
  trivial
end Definitions

private def probes (m : key.t → Option val.t) : List (Option Bool) :=
  [(m (0, false)), (m (1, false)), (m (1, true)), (m (2, false))]

example : probes (MAP_SIG.singleton key val (1, false) true) = [none,some true,some true,none] := rfl
example : probes (MAP_SIG.insert key val (1, false) false (fun _ => some true)) =
    [some true,some false,some false,some true] := rfl
example : probes (MAP_SIG.delete key val (1, false) (fun _ => some true)) = [some true,none,none,some true] := rfl
example : probes (MAP_SIG.filter_lt key val (1, false) (fun _ => some true)) = [some true,none,none,none] := rfl
example : probes (MAP_SIG.filter_gt key val (1, false) (fun _ => some true)) = [none,none,none,some true] := rfl
example : MAP_SIG.merge key val (fun _ => none) (fun _ => none) (0,false) = none := rfl
example : MAP_SIG.merge key val (fun _ => some true) (fun _ => none) (0,false) = some true := rfl
example : MAP_SIG.merge key val (fun _ => none) (fun _ => some true) (0,false) = some true := rfl
example : MAP_SIG.merge key val (fun _ => some true) (fun _ => some true) (0,false) = some true := rfl
example : MAP_SIG.merge key val (fun _ => some true) (fun _ => some false) (0,false) = none := rfl
example : MAP_SIG.merge key val (fun _ => some false) (fun _ => some true) (0,false) = none := rfl
example : ¬keys_keys_lt key (MAP_SIG.domain key val (fun _ => some true))
    (MAP_SIG.domain key val (fun _ => some false)) := by
  intro h
  exact key.lt_strorder.irrefl (0,false) (h _ _ trivial trivial)

example : MAP_SIG.singleton highKey highValue (1, ⟨false⟩) ⟨7⟩ (1, ⟨true⟩) = some ⟨7⟩ := rfl
example : MAP_SIG.merge highKey highValue (fun _ => some ⟨7⟩) (fun _ => some ⟨8⟩) (1, ⟨true⟩) = none := rfl

private theorem empty_keys {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (x : K.t)
    (h : SearchTree.key_set T K T.empty x) : False := (SearchTree.key_set_empty T K x).mp h

theorem leaf_search {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (n : N.t) :
    SearchTree.SearchTree T K (T.make_tree n T.empty T.empty) :=
  (SearchTree.SearchTree_make_tree T K n T.empty T.empty).mpr
    ⟨fun k hk => (empty_keys T K k hk).elim, fun k hk => (empty_keys T K k hk).elim,
      SearchTree.SearchTree_empty T K, SearchTree.SearchTree_empty T K⟩

private theorem leaf_keys {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (n : N.t) (k : K.t) :
    SearchTree.key_set T K (T.make_tree n T.empty T.empty) k ↔ K.eq k (K.of_node n) := by
  have h := SearchTree.key_set_make_tree T K n T.empty T.empty k
  have he : SearchTree.key_set T K T.empty k ↔ False := SearchTree.key_set_empty T K k
  simpa only [KEY_NOTAIION_SIG.Union, Sets_singleton_setoid, he, false_or, or_false] using h

private def leaf (n : Nat × Bool) := tree.make_tree n tree.empty tree.empty
private def leafMap (n : Nat × Bool) := MAP_SIG.merge key val
  (MAP_SIG.merge key val (MAP_SIG.empty key val) (MAP_SIG.singleton key val n n.2)) (MAP_SIG.empty key val)
private theorem leaf_abs (n : Nat × Bool) : Abstraction.Abs tree key val (leaf n) (leafMap n) :=
  Abstraction.Abs_make_tree tree key val n _ _ _ _ (leaf_search tree key n)
    (Abstraction.Abs_empty tree key val) (Abstraction.Abs_empty tree key val)
private def sample := tree.make_tree (2,false) (leaf (1,true)) (leaf (3,true))
private theorem sample_search : SearchTree.SearchTree tree key sample := by
  apply (SearchTree.SearchTree_make_tree tree key _ _ _).mpr
  refine ⟨?_, ?_, leaf_search tree key _, leaf_search tree key _⟩
  · intro x hx
    have he := (leaf_keys tree key (1,true) x).mp hx
    change x.1 = 1 at he
    change x.1 < 2
    omega
  · intro x hx
    have he := (leaf_keys tree key (3,true) x).mp hx
    change x.1 = 3 at he
    change 2 < x.1
    omega
private def sampleMap := MAP_SIG.merge key val
  (MAP_SIG.merge key val (leafMap (1,true)) (MAP_SIG.singleton key val (2,false) false)) (leafMap (3,true))
private theorem sample_abs : Abstraction.Abs tree key val sample sampleMap :=
  Abstraction.Abs_make_tree tree key val (2,false) _ _ _ _ sample_search (leaf_abs (1,true)) (leaf_abs (3,true))

example : probes sampleMap = [none,some true,some true,some false] := rfl
example : sampleMap (3,false) = some true := rfl
example : Abstraction.Abs tree key val (leaf (1,true)) (MAP_SIG.filter_lt key val (2,false) sampleMap) ∧
    Abstraction.Abs tree key val (leaf (3,true)) (MAP_SIG.filter_gt key val (2,false) sampleMap) ∧
    sampleMap (2,false) = some false :=
  Abstraction.Abs_make_tree_revert tree key val (2,false) _ _ sampleMap sample_search sample_abs
example : ¬Abstraction.tree_kv tree key val sample (2,true) true := by
  intro h
  have he := (sample_abs _ _).mpr h
  have hbad : false = true := Option.some.inj he
  cases hbad
example : ¬Abstraction.tree_kv tree key val sample (4,true) true := by
  intro h
  have he := (sample_abs _ _).mpr h
  contradiction

-- Key-set expansion, map-domain transport, merge/unmerge and sublist extraction compose.
example : keys_list_lt key
    ([leafMap (1,true), MAP_SIG.singleton key val (2,false) false, leafMap (3,true)].map (MAP_SIG.domain key val)) := by
  have h0 : keys_list_lt key [SearchTree.key_set tree key sample] :=
    ⟨keys_keys_lt_empty_set key _, trivial⟩
  have h1 := SearchTree.key_set_list_lt_make_tree tree key [] [] (2,false) _ _ sample_search h0
  have h2 := keys_list_lt_replace_1 key [] _ _ _ (Abstraction.Abs_domain tree key val _ _ (leaf_abs (1,true))) h1
  have h3 := keys_list_lt_replace_1 key [MAP_SIG.domain key val (leafMap (1,true))] _ _ _
    (fun k => (MapFacts.singleton_domain key val (2,false) false k).symm) h2
  have h4 := keys_list_lt_replace_1 key
    [MAP_SIG.domain key val (leafMap (1,true)), MAP_SIG.domain key val (MAP_SIG.singleton key val (2,false) false)] _ _ []
    (Abstraction.Abs_domain tree key val _ _ (leaf_abs (3,true))) h3
  have h5 := MapFacts.domain_list_lt_merge key val [] (leafMap (1,true)) (MAP_SIG.singleton key val (2,false) false) [leafMap (3,true)] h4
  have h6 := MapFacts.domain_sublist_lt key val [] [leafMap (1,true), MAP_SIG.singleton key val (2,false) false] [leafMap (3,true)] h4
  exact MapFacts.domain_list_lt_unmerge key val [] _ _ _ ((keys_list_lt_len_2 key _ _).mp h6) h5

def highLeaf := highTree.make_tree ⟨1⟩ highTree.empty highTree.empty
def highMap := MAP_SIG.merge highKey highValue
  (MAP_SIG.merge highKey highValue (MAP_SIG.empty highKey highValue) (MAP_SIG.singleton highKey highValue (highKey.of_node ⟨1⟩) ⟨1⟩))
  (MAP_SIG.empty highKey highValue)
theorem highAbs : Abstraction.Abs.{2,4,6,3,5} highTree highKey highValue highLeaf highMap :=
  Abstraction.Abs_make_tree.{2,4,6,3,5} highTree highKey highValue ⟨1⟩ _ _ _ _ (leaf_search.{2,4,6,3} highTree highKey ⟨1⟩)
    (Abstraction.Abs_empty.{2,4,6,3,5} highTree highKey highValue) (Abstraction.Abs_empty.{2,4,6,3,5} highTree highKey highValue)
example : Abstraction.tree_kv.{2,4,6,3,5} highTree highKey highValue highLeaf (1,⟨true⟩) ⟨1⟩ :=
  (highAbs _ _).mp rfl
example : SearchTree.key_set.{2,4,6,3} highTree highKey highLeaf (1,⟨true⟩) :=
  Abstraction.tree_kv_key_set.{2,4,6,3,5} highTree highKey highValue highLeaf _ _ ((highAbs _ _).mp rfl)
example : Abstraction.Abs.{2,4,6,3,5} highTree highKey highValue highTree.empty (MAP_SIG.filter_lt highKey highValue (highKey.of_node ⟨1⟩) highMap) ∧
    Abstraction.Abs.{2,4,6,3,5} highTree highKey highValue highTree.empty (MAP_SIG.filter_gt highKey highValue (highKey.of_node ⟨1⟩) highMap) ∧
    highMap (highKey.of_node ⟨1⟩) = some (highValue.of_node ⟨1⟩) :=
  Abstraction.Abs_make_tree_revert.{2,4,6,3,5} highTree highKey highValue ⟨1⟩ _ _ highMap (leaf_search.{2,4,6,3} highTree highKey ⟨1⟩) highAbs

example : ¬SearchTree.SearchTree tree key
    (tree.make_tree (1,false) (tree.make_tree (1,true) tree.empty tree.empty) tree.empty) := by
  intro h
  have hl := ((SearchTree.SearchTree_make_tree tree key _ _ _).mp h).1
  have hm : SearchTree.key_set tree key (tree.make_tree (1,true) tree.empty tree.empty) (1,false) := by
    exact (SearchTree.key_set_make_tree tree key _ _ _ _).mpr (Or.inl (Or.inr rfl))
  exact key.lt_strorder.irrefl (1,false) (hl _ hm)

section LocalNotation
binary_tree_map_notation key val
binary_tree_search_notation tree key
example (m : key.t → Option val.t) : m.(domain) = MAP_SIG.domain key val m := rfl
example (m n p : key.t → Option val.t) : m + n + p = MAP_SIG.merge key val (MAP_SIG.merge key val m n) p := rfl
example (m n : key.t → Option val.t) : (m === n) = (∀ k, m k = n k) := rfl
example (m n : key.t → Option val.t) (h : m === n) (k : key.t) : m k = n k := h k
example (m : key.t → Option val.t) : m === m := fun _ => rfl
example (m n p : key.t → Option val.t) (hmn : m === n) (hnp : n === p) : m === p :=
  fun k => (hmn k).trans (hnp k)
example : MAP_SIG.singleton key val (1,false) true === MAP_SIG.singleton key val (1,true) true := by
  intro k
  rfl
#check_failure (Nat === Eq)
example (tr : tree.t) : tr.(keys) = SearchTree.key_set tree key tr := rfl
end LocalNotation
section HighNotation
binary_tree_map_notation highKey highValue
example (m n : highKey.t → Option highValue.t) : (m === n) = (∀ k, m k = n k) := rfl
example (m : highKey.t → Option highValue.t) : m === m := fun _ => rfl
end HighNotation
example : (1 : Nat) + 2 = 3 := rfl
run_cmd do
  match Lean.Parser.runParserCategory (← Lean.getEnv) `term "(Nat === Eq)" with
  | .error _ => pure ()
  | .ok _ => throwError "local map notation leaked outside its section"

#print axioms MapFacts.merge_iff
#print axioms MapFacts.domain_list_lt_unmerge
#print axioms SearchTree.SearchTree_make_tree
#print axioms Abstraction.tree_kv_key_set
#print axioms Abstraction.Abs_make_tree
#print axioms Abstraction.Abs_make_tree_revert
end AUXLibBinaryTreeMapTests
