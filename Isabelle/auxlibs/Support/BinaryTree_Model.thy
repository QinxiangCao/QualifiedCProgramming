theory BinaryTree_Model
  imports AUXLib.BinaryTree
begin

interpretation HOL_Tree_Model: BIN_TREE_SIG Leaf
    "\<lambda>n l r. Node l n r" rep_tree_fold
proof standard
  show "P Leaf \<Longrightarrow>
      (\<And>n l r. P l \<Longrightarrow> P r \<Longrightarrow> P (Node l n r)) \<Longrightarrow> P tr"
    for P tr
    by (induction tr) auto
  show "rep_tree_fold f1 f2 Leaf = f1" for f1 f2 by simp
  show "rep_tree_fold f1 f2 (Node l n r) =
      f2 n l (rep_tree_fold f1 f2 l) r (rep_tree_fold f1 f2 r)"
    for f1 f2 l n r by simp
qed

end
