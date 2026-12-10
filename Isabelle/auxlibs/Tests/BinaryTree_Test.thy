theory BinaryTree_Test
  imports AUXLib.BinaryTree_Model
begin

definition abs_key_equiv :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "abs_key_equiv x y \<longleftrightarrow> \<bar>x\<bar> = \<bar>y\<bar>"

definition abs_key_less :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "abs_key_less x y \<longleftrightarrow> \<bar>x\<bar> < \<bar>y\<bar>"

definition abs_key_compare :: "int \<Rightarrow> int \<Rightarrow> order_decision" where
  "abs_key_compare x y = linorder_compare \<bar>x\<bar> \<bar>y\<bar>"

interpretation Abs_Key: KEY_SIG abs_key_equiv abs_key_less abs_key_compare
  abs_key_equiv fst
proof standard
  show "equivp abs_key_equiv"
  proof (rule equivpI)
    show "reflp abs_key_equiv" by (rule reflpI; simp add: abs_key_equiv_def)
    show "symp abs_key_equiv" by (rule sympI; auto simp: abs_key_equiv_def)
    show "transp abs_key_equiv" by (rule transpI; auto simp: abs_key_equiv_def)
  qed
qed (auto simp: abs_key_equiv_def abs_key_less_def abs_key_compare_def
    linorder_compare_def)

interpretation Ord_Key: KEY_SIG "(=)" "(<)" linorder_compare "(=)" fst
  by unfold_locales (auto simp: equivp_def linorder_compare_def)

interpretation Nat_Value: VALUE_SIG snd "(=)"
  by unfold_locales simp

lemma setoid_decision_is_a_value:
  "(if Abs_Key.lt_le_dec (1::int) (-1) then 7 else 9) = (9::nat)"
  "(if Abs_Key.lt_le_dec (1::int) (-2) then 7 else 9) = (7::nat)"
  by (simp_all add: Abs_Key.lt_le_dec_def Abs_Key.dec_def
      abs_key_compare_def linorder_compare_def)

interpretation Abs_Map: MAP_SIG abs_key_equiv abs_key_less abs_key_compare
  abs_key_equiv fst snd "(=)"
  by unfold_locales
    (auto simp: abs_key_equiv_def abs_key_less_def abs_key_compare_def
      linorder_compare_def equivp_def)

interpretation Ord_Map: MAP_SIG "(=)" "(<)" linorder_compare "(=)" fst snd "(=)"
  by unfold_locales (auto simp: equivp_def linorder_compare_def)

datatype 'a wrapped_tree = WEmpty | WNode 'a "'a wrapped_tree" "'a wrapped_tree"

primrec wrapped_rec where
  "wrapped_rec f1 f2 WEmpty = f1"
| "wrapped_rec f1 f2 (WNode n l r) =
    f2 n l (wrapped_rec f1 f2 l) r (wrapped_rec f1 f2 r)"

interpretation Wrapped_Tree: BIN_TREE_SIG WEmpty WNode wrapped_rec
proof standard
  show "P WEmpty \<Longrightarrow>
      (\<And>n l r. P l \<Longrightarrow> P r \<Longrightarrow> P (WNode n l r)) \<Longrightarrow> P tr"
    for P tr by (induction tr) auto
qed simp_all

interpretation Wrapped_Basic: BinaryTreeBasic WEmpty WNode wrapped_rec
  by unfold_locales

interpretation Wrapped_Search: SearchTree WEmpty WNode wrapped_rec
  abs_key_equiv abs_key_less abs_key_compare abs_key_equiv fst
  by unfold_locales

interpretation Wrapped_Abs: Abstraction WEmpty WNode wrapped_rec
  abs_key_equiv abs_key_less abs_key_compare abs_key_equiv fst snd "(=)"
  by unfold_locales

interpretation Wrapped_Lookup: BinTreeLookup WEmpty WNode wrapped_rec
  abs_key_equiv abs_key_less abs_key_compare abs_key_equiv fst snd "(=)"
  by unfold_locales

interpretation Wrapped_Insert: BinTreeInsert WEmpty WNode wrapped_rec
  abs_key_equiv abs_key_less abs_key_compare abs_key_equiv fst snd "(=)"
  by unfold_locales

interpretation Wrapped_Delete: BinTreeDelete WEmpty WNode wrapped_rec
  abs_key_equiv abs_key_less abs_key_compare abs_key_equiv fst snd "(=)"
  by unfold_locales

interpretation HOL_Basic: BinaryTreeBasic Leaf "\<lambda>n l r. Node l n r" rep_tree_fold
  by unfold_locales

interpretation HOL_Search: SearchTree Leaf "\<lambda>n l r. Node l n r" rep_tree_fold
  "(=)" "(<)" linorder_compare "(=)" fst
  by unfold_locales (auto simp: equivp_def linorder_compare_def)

interpretation HOL_Abs: Abstraction Leaf "\<lambda>n l r. Node l n r" rep_tree_fold
  "(=)" "(<)" linorder_compare "(=)" fst snd "(=)"
  by unfold_locales (auto simp: equivp_def linorder_compare_def)

interpretation HOL_Lookup: BinTreeLookup Leaf "\<lambda>n l r. Node l n r" rep_tree_fold
  "(=)" "(<)" linorder_compare "(=)" fst snd "(=)"
  by unfold_locales (auto simp: equivp_def linorder_compare_def)

interpretation HOL_Insert: BinTreeInsert Leaf "\<lambda>n l r. Node l n r" rep_tree_fold
  "(=)" "(<)" linorder_compare "(=)" fst snd "(=)"
  by unfold_locales (auto simp: equivp_def linorder_compare_def)

interpretation HOL_Delete: BinTreeDelete Leaf "\<lambda>n l r. Node l n r" rep_tree_fold
  "(=)" "(<)" linorder_compare "(=)" fst snd "(=)"
  by unfold_locales (auto simp: equivp_def linorder_compare_def)

lemma wrapped_tree_is_not_hol_tree_definition:
  "Wrapped_Tree.t_case False (\<lambda>_ _ _. True)
    (WNode ((0::int), 0::nat) WEmpty WEmpty)"
  by (simp add: Wrapped_Tree.t_case_make_tree)

lemma wrapped_tree_roundtrip:
  "Wrapped_Tree.tree_decode (Wrapped_Tree.tree_encode tr) = tr"
  by simp

lemma wrapped_tree_elements_direction:
  "Wrapped_Basic.elements (WNode n l r) =
    n # Wrapped_Basic.elements l @ Wrapped_Basic.elements r"
  by (simp add: Wrapped_Basic.elements_def Wrapped_Tree.t_rect_make_tree)

lemma setoid_singleton_contains_equivalent_key:
  "(-1::int) \<in> Abs_Map.Sets_singleton_setoid 1"
  by (simp add: Abs_Map.Sets_singleton_setoid_def abs_key_equiv_def)

lemma setoid_singleton_is_not_leibniz_singleton:
  "Abs_Map.Sets_singleton_setoid (1::int) \<noteq> {1}"
proof
  assume equal: "Abs_Map.Sets_singleton_setoid (1::int) = {1}"
  have "(-1::int) \<in> Abs_Map.Sets_singleton_setoid 1"
    by (rule setoid_singleton_contains_equivalent_key)
  with equal show False by simp
qed

lemma two_key_instances_remain_distinct:
  "Abs_Map.singleton (1::int) v (-1) = Some v"
  "Ord_Map.singleton (1::int) v (-1) = None"
  by (simp_all add: Abs_Map.singleton_def Ord_Map.singleton_def
      abs_key_equiv_def)

definition sample_tree :: "(int \<times> nat) wrapped_tree" where
  "sample_tree = WNode (2, 20) (WNode (-1, 10) WEmpty WEmpty)
    (WNode (3, 30) WEmpty WEmpty)"

lemma sample_search_tree: "Wrapped_Search.SearchTree sample_tree"
  by (simp add: sample_tree_def Wrapped_Search.SearchTree_make_tree
      Wrapped_Search.SearchTree_empty Wrapped_Search.key_set_empty
      Wrapped_Search.key_set_make_tree Abs_Map.keys_key_lt_def
      Abs_Map.key_keys_lt_def Abs_Map.Sets_singleton_setoid_def abs_key_less_def
      abs_key_equiv_def)

lemma lookup_respects_non_leibniz_key:
  "Wrapped_Lookup.look_up 1 sample_tree = Some 10"
  by (simp add: sample_tree_def Wrapped_Lookup.look_up_def
      Wrapped_Tree.t_rect_make_tree Wrapped_Tree.t_rect_empty
      Abs_Key.dec_def abs_key_compare_def linorder_compare_def)

lemma insert_replaces_equivalent_key:
  "Wrapped_Lookup.look_up (-1)
      (Wrapped_Insert.insert (1, 11) sample_tree) = Some 11"
  by (simp add: sample_tree_def Wrapped_Insert.insert_def
      Wrapped_Lookup.look_up_def Wrapped_Tree.t_rect_make_tree
      Wrapped_Tree.t_rect_empty Abs_Key.dec_def abs_key_compare_def
      linorder_compare_def)

lemma delete_removes_equivalence_class:
  "1 \<notin> Wrapped_Search.key_set (Wrapped_Delete.delete (-1) sample_tree)"
  using Wrapped_Delete.delete_key_set[OF sample_search_tree, of "-1"]
  by (simp add: abs_key_equiv_def Abs_Map.Sets_singleton_setoid_def)

lemma swap_and_pushdown_preserve_delete_semantics:
  "Wrapped_Search.key_set (Wrapped_Delete.swap_delete (-1) sample_tree) =
    Wrapped_Search.key_set (Wrapped_Delete.pushdown_delete (-1) sample_tree)"
  using Wrapped_Delete.swap_delete_key_set[OF sample_search_tree, of "-1"]
    Wrapped_Delete.pushdown_delete_key_set[OF sample_search_tree, of "-1"]
  by simp

lemma abstract_tree_model_contract:
  "HOL_Tree_Model.t_case e f (Node l n r) = f n l r"
  by (rule HOL_Tree_Model.t_case_make_tree)

lemma merge_conflict_contract:
  assumes "v1 \<noteq> v2"
  shows "Abs_Map.merge (\<lambda>_. Some v1) (\<lambda>_. Some v2) k = None"
  using assms by (simp add: Abs_Map.merge_def)

end
