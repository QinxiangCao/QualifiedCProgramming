theory BstFacts
  imports BstPure
begin

context BstPureSig
begin

abbreviation pre_remainder where
  "pre_remainder l k v r \<equiv> combine_tree (pre_path (find_pre l k v r)) (pre_left (find_pre l k v r))"

lemma keys_inclusion_lt1:
  "ks1 \<subseteq> ks2 \<Longrightarrow> (\<forall>q\<in>ks2. key_lt q k) \<Longrightarrow> (\<forall>q\<in>ks1. key_lt q k)"
  by blast

lemma keys_inclusion_lt2:
  "ks1 \<subseteq> ks2 \<Longrightarrow> (\<forall>q\<in>ks2. key_lt k q) \<Longrightarrow> (\<forall>q\<in>ks1. key_lt k q)"
  by blast

lemma make_tree_keys_include:
  "key_set l \<subseteq> key_set l' \<Longrightarrow> key_set r \<subseteq> key_set r' \<Longrightarrow>
    key_set (Node l (k,v) r) \<subseteq> key_set (Node l' (k,v) r')"
  by (auto simp: key_set_Node)

lemma key_set_combine_tree_app:
  "key_set (combine_tree (pt @ [RH k v tr']) tr) =
    key_set (combine_tree pt tr) \<union> {k} \<union> key_set tr'"
  by (auto simp: combine_tree_make_tree key_set_Node)

lemma find_pre_key_set_split:
  "key_set (Node l (k,v) r) = key_set (pre_remainder l k v r) \<union> {pre_key (find_pre l k v r)}"
proof (induction r arbitrary: l k v)
  case Leaf
  then show ?case by (auto simp: key_set_Leaf key_set_Node)
next
  case (Node a kv b)
  then show ?case
    by (cases kv; auto simp: Let_def combine_tree_make_tree key_set_Node)
qed

lemma key_set_combine_tree_find_pre:
  "key_set (pre_remainder l k v r) \<union> {pre_key (find_pre l k v r)} =
    (key_set l \<union> key_set r) \<union> {k}"
  using find_pre_key_set_split[of l k v r] by (auto simp: key_set_Node)

lemma key_set_in_root: "k \<in> key_set (Node l (k,v) r)"
  by (simp add: key_set_Node)

lemma pre_key_subset_tree:
  "SearchTree (Node l (k,v) r) \<Longrightarrow> pre_key (find_pre l k v r) \<in> key_set (Node l (k,v) r)"
  by (simp only: find_pre_key_set_split; simp)

lemma pre_key_lt_root:
  "SearchTree (Node (Node l (k,v) r) (root,rootValue) sibling) \<Longrightarrow>
    key_lt (pre_key (find_pre l k v r)) root"
  using pre_key_subset_tree by (auto simp: SearchTree_Node)

lemma pre_key_gt_root:
  "SearchTree (Node sibling (root,rootValue) (Node l (k,v) r)) \<Longrightarrow>
    key_lt root (pre_key (find_pre l k v r))"
  using pre_key_subset_tree by (auto simp: SearchTree_Node)

lemma find_pre_remaining_subset:
  "key_set (pre_remainder l k v r) \<subseteq> key_set (Node l (k,v) r)"
  by (subst find_pre_key_set_split; blast)

lemma rt_key_lt_combine_pre:
  "SearchTree (Node sibling (root,rootValue) (Node l (k,v) r)) \<Longrightarrow>
    (\<forall>q\<in>key_set (pre_remainder l k v r). key_lt root q)"
  using find_pre_remaining_subset by (auto simp: SearchTree_Node; blast)

lemma find_pre_tree_kv_split:
  "tree_kv (Node l (k,v) r) q w \<longleftrightarrow>
    tree_kv (pre_remainder l k v r) q w \<or>
    (q = pre_key (find_pre l k v r) \<and> w = pre_value (find_pre l k v r))"
proof (induction r arbitrary: l k v)
  case Leaf
  then show ?case by (auto simp: tree_kv_Leaf tree_kv_Node)
next
  case (Node a kv b)
  then show ?case
    by (cases kv; auto simp: Let_def combine_tree_make_tree tree_kv_Node)
qed

lemma tree_kv_make_tree_equiv:
  "tree_kv (Node l (k,v) r) q w \<longleftrightarrow> tree_kv (Node l (fst (k,v), snd (k,v)) r) q w"
  by simp

lemma tree_kv_key_l:
  "SearchTree (Node l (k,v) r) \<Longrightarrow> tree_kv l q w \<Longrightarrow> key_lt q k"
  using Tree.tree_kv_key_set by (auto simp: SearchTree_Node)

lemma tree_kv_key_r:
  "SearchTree (Node l (k,v) r) \<Longrightarrow> tree_kv r q w \<Longrightarrow> key_lt k q"
  using Tree.tree_kv_key_set by (auto simp: SearchTree_Node)

lemma tree_kv_combine_tree_iff:
  "tree_kv (combine_tree (pt @ [RH k0 v0 tr0]) tr) k v \<longleftrightarrow>
    tree_kv (combine_tree pt tr) k v \<or> tree_kv tr0 k v \<or> (k=k0 \<and> v=v0)"
  by (auto simp: combine_tree_make_tree tree_kv_Node)

lemma tree_kv_key_combine_lt:
  "SearchTree (Node (Node l1 (k1,v1) r1) (k,v) r) \<Longrightarrow>
    tree_kv (pre_remainder l1 k1 v1 r1) q w \<Longrightarrow> key_lt q k"
  using tree_kv_key_l find_pre_tree_kv_split by blast

lemma tree_kv_key_combine_gt:
  "SearchTree (Node l (k1,v1) (Node l2 (k,v) r2)) \<Longrightarrow>
    tree_kv (pre_remainder l2 k v r2) q w \<Longrightarrow> key_lt k1 q"
  using tree_kv_key_r find_pre_tree_kv_split by blast

lemma tree_kv_pre:
  "SearchTree (Node l (k,v) r) \<Longrightarrow>
    tree_kv (Node l (k,v) r) (pre_key (find_pre l k v r)) (pre_value (find_pre l k v r))"
  by (simp only: find_pre_tree_kv_split; simp)

lemma tree_kv_combine_make:
  "SearchTree (Node l (k,v) r) \<Longrightarrow> tree_kv (pre_remainder l k v r) q w \<Longrightarrow>
    tree_kv (Node l (k,v) r) q w"
  using find_pre_tree_kv_split by blast

lemma tree_kv_lt_pre:
  "SearchTree (Node l (k,v) r) \<Longrightarrow> tree_kv (Node l (k,v) r) q w \<Longrightarrow>
    key_lt q (pre_key (find_pre l k v r)) \<Longrightarrow> tree_kv (pre_remainder l k v r) q w"
  using find_pre_tree_kv_split key_lt_irrefl by blast

lemma find_pre_remaining_ordered:
  "SearchTree (Node l (k,v) r) \<Longrightarrow>
    SearchTree (pre_remainder l k v r) \<and>
    (\<forall>q\<in>key_set (pre_remainder l k v r). key_lt q (pre_key (find_pre l k v r)))"
proof (induction r arbitrary: l k v)
  case Leaf
  then show ?case by (simp add: SearchTree_Node)
next
  case (Node a kv b)
  then show ?case
    using find_pre_remaining_subset pre_key_subset_tree key_lt_trans
    by (cases kv; auto simp: Let_def combine_tree_make_tree SearchTree_Node key_set_Node; blast)
qed

lemma searchtree_pre_combine:
  "SearchTree (Node l (k,v) r) \<Longrightarrow> SearchTree (pre_remainder l k v r)"
  using find_pre_remaining_ordered by blast

lemma pre_key_gt_left_tr_key:
  "SearchTree (Node l (k,v) r) \<Longrightarrow>
    (\<forall>q\<in>key_set (pre_remainder l k v r). key_lt q (pre_key (find_pre l k v r)))"
  using find_pre_remaining_ordered by blast

lemma tree_kv_pre_max:
  "SearchTree (Node l (k,v) r) \<Longrightarrow> tree_kv (Node l (k,v) r) q w \<Longrightarrow>
    \<not> key_lt (pre_key (find_pre l k v r)) q"
  using find_pre_tree_kv_split pre_key_gt_left_tr_key Tree.tree_kv_key_set key_lt_asymm key_lt_irrefl by blast

lemma tree_kv_unique_in_pre:
  "SearchTree (Node l (k,v) r) \<Longrightarrow> tree_kv (Node l (k,v) r) q w \<Longrightarrow>
    q = pre_key (find_pre l k v r) \<Longrightarrow> w = pre_value (find_pre l k v r)"
  using find_pre_tree_kv_split pre_key_gt_left_tr_key Tree.tree_kv_key_set key_lt_irrefl by blast

lemma delete_keys_include:
  "SearchTree tr \<Longrightarrow> key_set (tree_delete' target tr) \<subseteq> key_set tr"
proof (induction tr)
  case Leaf
  then show ?case by simp
next
  case (Node l kv r)
  then show ?case using find_pre_remaining_subset find_pre_key_set_split
    by (cases kv; cases l;
      auto simp: SearchTree_Node key_set_Node key_set_Leaf Let_def split: if_splits prod.splits; blast)
qed

lemma tree_delete'_tree_kv:
  "SearchTree tr \<Longrightarrow>
    (tree_kv (tree_delete' target tr) q w \<longleftrightarrow> q \<noteq> target \<and> tree_kv tr q w)"
proof (induction tr)
  case Leaf
  then show ?case by (simp add: tree_kv_Leaf)
next
  case (Node l kv r)
  then show ?case
    using find_pre_tree_kv_split tree_kv_key_l tree_kv_key_r pre_key_subset_tree
      Tree.tree_kv_key_set key_lt_irrefl key_lt_asymm key_trichotomy
    by (cases kv; cases l;
      auto simp: SearchTree_Node tree_kv_Node tree_kv_Leaf Let_def split: if_splits prod.splits; blast)
qed

lemma delete'_SearchTree:
  "SearchTree tr \<Longrightarrow> SearchTree (tree_delete' target tr)"
proof (induction tr)
  case Leaf
  then show ?case by (simp add: SearchTree_Leaf)
next
  case (Node l kv r)
  then show ?case
    using delete_keys_include find_pre_remaining_ordered pre_key_subset_tree key_lt_trans
    by (cases kv; cases l;
      auto simp: SearchTree_Node SearchTree_Leaf key_set_Leaf Let_def split: if_splits prod.splits; blast)
qed

lemma delete'_Abs:
  "SearchTree tr \<Longrightarrow> Abs tr m \<Longrightarrow> Abs (tree_delete' target tr) (map_delete target m)"
  using tree_delete'_tree_kv
  by (auto simp: Tree.Abs_def Tree.map.delete_def key_eq_dec_spec)

lemma tree_kv_key_l_del:
  "SearchTree (Node l (k,v) r) \<Longrightarrow> tree_kv (tree_delete' target l) q w \<Longrightarrow> key_lt q k"
  using tree_delete'_tree_kv tree_kv_key_l by (auto simp: SearchTree_Node; blast)

lemma tree_kv_key_r_del:
  "SearchTree (Node l (k,v) r) \<Longrightarrow> tree_kv (tree_delete' target r) q w \<Longrightarrow> key_lt k q"
  using tree_delete'_tree_kv tree_kv_key_r by (auto simp: SearchTree_Node; blast)

lemma tree_kv_delete_neq:
  "SearchTree tr \<Longrightarrow> tree_kv (tree_delete' target tr) k v \<Longrightarrow> target \<noteq> k"
  using tree_delete'_tree_kv by blast

end

end
