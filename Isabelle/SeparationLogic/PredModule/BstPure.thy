theory BstPure
  imports BstKeyValue AUXLib.BinaryTree_Model
begin

type_synonym ('key, 'value) bst_tree = "('key \<times> 'value) tree"
type_synonym ('key, 'value) bst_mapping = "'key \<Rightarrow> 'value option"

datatype ('key, 'value) half_tree =
    LH 'key 'value "('key, 'value) bst_tree"
  | RH 'key 'value "('key, 'value) bst_tree"

type_synonym ('key, 'value) partial_tree = "('key, 'value) half_tree list"

fun combine_tree :: "('key, 'value) partial_tree \<Rightarrow> ('key, 'value) bst_tree \<Rightarrow> ('key, 'value) bst_tree" where
  "combine_tree [] tr = tr"
| "combine_tree (LH k v r # pt) tr = combine_tree pt (Node tr (k,v) r)"
| "combine_tree (RH k v l # pt) tr = combine_tree pt (Node l (k,v) tr)"

abbreviation empty_partial_tree :: "('key, 'value) partial_tree" where
  "empty_partial_tree \<equiv> []"

lemma combine_tree_append:
  "combine_tree (pt1 @ pt2) tr = combine_tree pt2 (combine_tree pt1 tr)"
  by (induction pt1 arbitrary: tr; auto split: half_tree.splits)

lemma combine_tree_make_tree:
  "combine_tree (pt @ [RH k v l]) tr = Node l (k,v) (combine_tree pt tr)"
  by (simp add: combine_tree_append)

lemma combine_tree_make_tree_left:
  "combine_tree (pt @ [LH k v r]) tr = Node (combine_tree pt tr) (k,v) r"
  by (simp add: combine_tree_append)

lemma combine_tree_pt_assoc:
  "combine_tree pt1 (combine_tree pt2 tr) = combine_tree (pt2 @ pt1) tr"
  by (simp add: combine_tree_append)

record ('key, 'value) get_right_most_result =
  pre_path :: "('key, 'value) partial_tree"
  pre_key :: 'key
  pre_value :: 'value
  pre_left :: "('key, 'value) bst_tree"

fun find_pre :: "('key, 'value) bst_tree \<Rightarrow> 'key \<Rightarrow> 'value \<Rightarrow>
    ('key, 'value) bst_tree \<Rightarrow> ('key, 'value) get_right_most_result" where
  "find_pre l k v Leaf = \<lparr>pre_path=[], pre_key=k, pre_value=v, pre_left=l\<rparr>"
| "find_pre l k v (Node a (y,w) b) =
    (let res = find_pre a y w b in res\<lparr>pre_path := pre_path res @ [RH k v l]\<rparr>)"

lemma find_pre_reconstruct:
  "combine_tree (pre_path (find_pre l k v r))
    (Node (pre_left (find_pre l k v r)) (pre_key (find_pre l k v r), pre_value (find_pre l k v r)) Leaf) =
      Node l (k,v) r"
  by (induction r arbitrary: l k v; auto simp: Let_def combine_tree_make_tree split: prod.splits)

locale BstPureSig = BstKeyValueSig
begin

sublocale Tree: BinTreeInsert "Leaf :: ('key, 'value) bst_tree" "\<lambda>n l r. Node l n r" rep_tree_fold
  "(=)" key_lt key_compare key_eq_dec fst snd value_eq_dec
  by unfold_locales
    (auto simp: equivp_def key_lt_irrefl key_trichotomy compare_iff key_eq_dec_spec
      value_eq_dec_spec intro: key_lt_trans)

sublocale Delete: BinTreeDelete "Leaf :: ('key, 'value) bst_tree" "\<lambda>n l r. Node l n r" rep_tree_fold
  "(=)" key_lt key_compare key_eq_dec fst snd value_eq_dec
  by unfold_locales

abbreviation tree_insert where "tree_insert k v \<equiv> Tree.insert (k,v)"
abbreviation tree_pre_merge where "tree_pre_merge \<equiv> Delete.tree_pre_merge"
abbreviation tree_delete where "tree_delete \<equiv> Delete.delete"
abbreviation SearchTree where "SearchTree \<equiv> Tree.SearchTree"
abbreviation Abs where "Abs \<equiv> Tree.Abs"
abbreviation key_set where "key_set \<equiv> Tree.key_set"
abbreviation tree_kv where "tree_kv \<equiv> Tree.tree_kv"

fun tree_delete' :: "'key \<Rightarrow> ('key, 'value) bst_tree \<Rightarrow> ('key, 'value) bst_tree" where
  "tree_delete' x Leaf = Leaf"
| "tree_delete' x (Node l (k,v) r) =
    (if key_lt x k then Node (tree_delete' x l) (k,v) r
     else if x = k then
       (case l of Leaf \<Rightarrow> r | Node a (y,w) b \<Rightarrow>
         (let res = find_pre a y w b in
          Node (combine_tree (pre_path res) (pre_left res)) (pre_key res,pre_value res) r))
     else Node l (k,v) (tree_delete' x r))"

abbreviation map_insert where "map_insert \<equiv> Tree.map.insert"
abbreviation map_delete where "map_delete \<equiv> Tree.map.delete"

lemma key_set_Leaf: "key_set Leaf = {}"
  by (rule Tree.key_set_empty)

lemma key_set_Node: "key_set (Node l (k,v) r) = key_set l \<union> {k} \<union> key_set r"
  by (simp add: Tree.key_set_make_tree Sets_singleton_setoid_def)

lemma tree_kv_Leaf: "\<not> tree_kv Leaf k v"
  by (rule Tree.tree_kv_empty)

lemma tree_kv_Node:
  "tree_kv (Node l (k,v) r) q w \<longleftrightarrow> tree_kv l q w \<or> (q=k \<and> w=v) \<or> tree_kv r q w"
  by (simp add: Tree.tree_kv_make_tree_iff)

lemma SearchTree_Leaf: "SearchTree Leaf"
  by (rule Tree.SearchTree_empty)

lemma SearchTree_Node:
  "SearchTree (Node l (k,v) r) \<longleftrightarrow>
    (\<forall>q\<in>key_set l. key_lt q k) \<and> (\<forall>q\<in>key_set r. key_lt k q) \<and>
    SearchTree l \<and> SearchTree r"
  by (simp add: Tree.SearchTree_make_tree Tree.keys_key_lt_def Tree.key_keys_lt_def)

lemmas insert_SearchTree = Tree.insert_SearchTree
lemmas insert_Abs = Tree.insert_Abs
lemmas delete_SearchTree = Delete.delete_SearchTree
lemmas delete_Abs = Delete.delete_Abs

end

end
