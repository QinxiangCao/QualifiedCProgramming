theory BinaryTree_Algebra
  imports "HOL-Library.Tree"
begin

text \<open>
  Isabelle/HOL cannot store Rocq's rank-2 dependent recursor as a locale
  operation.  The source interface nevertheless provides, in particular, the
  recursor instance whose result is a HOL tree.  Together with the source
  induction rule and computation equations that instance presents the
  abstract carrier as the free binary tree algebra.  The locale below records
  exactly that representation witness and derives all fixed-result folds used
  by the BinaryTree functors.
\<close>

primrec rep_tree_fold ::
  "'result \<Rightarrow>
   ('node \<Rightarrow> 'node tree \<Rightarrow> 'result \<Rightarrow>
    'node tree \<Rightarrow> 'result \<Rightarrow> 'result) \<Rightarrow>
   'node tree \<Rightarrow> 'result"
where
  "rep_tree_fold empty_case node_case Leaf = empty_case"
| "rep_tree_fold empty_case node_case (Node l n r) =
    node_case n l (rep_tree_fold empty_case node_case l)
      r (rep_tree_fold empty_case node_case r)"

locale binary_tree_algebra =
  fixes bt_empty :: 'tree
    and bt_make_tree :: "'node \<Rightarrow> 'tree \<Rightarrow> 'tree \<Rightarrow> 'tree"
    and bt_rec_tree ::
      "'node tree \<Rightarrow>
       ('node \<Rightarrow> 'tree \<Rightarrow> 'node tree \<Rightarrow>
        'tree \<Rightarrow> 'node tree \<Rightarrow> 'node tree) \<Rightarrow>
       'tree \<Rightarrow> 'node tree"
  assumes bt_ind:
      "P bt_empty \<Longrightarrow>
       (\<And>n l r. P l \<Longrightarrow> P r \<Longrightarrow> P (bt_make_tree n l r)) \<Longrightarrow>
       P tr"
    and bt_rec_tree_empty:
      "bt_rec_tree f1 f2 bt_empty = f1"
    and bt_rec_tree_make_tree:
      "bt_rec_tree f1 f2 (bt_make_tree n l r) =
       f2 n l (bt_rec_tree f1 f2 l) r (bt_rec_tree f1 f2 r)"
begin

definition tree_encode :: "'tree \<Rightarrow> 'node tree" where
  "tree_encode tr =
    bt_rec_tree Leaf (\<lambda>n _ el _ er. Node el n er) tr"

primrec tree_decode :: "'node tree \<Rightarrow> 'tree" where
  "tree_decode Leaf = bt_empty"
| "tree_decode (Node l n r) =
    bt_make_tree n (tree_decode l) (tree_decode r)"

lemma tree_encode_empty [simp]: "tree_encode bt_empty = Leaf"
  by (simp add: tree_encode_def bt_rec_tree_empty)

lemma tree_encode_make_tree [simp]:
  "tree_encode (bt_make_tree n l r) =
   Node (tree_encode l) n (tree_encode r)"
  by (simp add: tree_encode_def bt_rec_tree_make_tree)

lemma tree_decode_encode [simp]: "tree_decode (tree_encode tr) = tr"
proof (rule bt_ind)
  show "tree_decode (tree_encode bt_empty) = bt_empty" by simp
next
  fix n l r
  assume "tree_decode (tree_encode l) = l"
    and "tree_decode (tree_encode r) = r"
  then show
    "tree_decode (tree_encode (bt_make_tree n l r)) = bt_make_tree n l r"
    by simp
qed

lemma tree_encode_decode [simp]: "tree_encode (tree_decode tr) = tr"
  by (induction tr) simp_all

lemma tree_encode_inj: "inj tree_encode"
  by (rule injI) (metis tree_decode_encode)

lemma tree_encode_surj: "surj tree_encode"
  by (rule surjI[where f=tree_decode]) simp

theorem tree_representation_bijection: "bij tree_encode"
  using tree_encode_inj tree_encode_surj by (simp add: bij_def)

lemma bt_empty_not_make_tree [simp]:
  "bt_empty \<noteq> bt_make_tree n l r"
  using tree_encode_empty tree_encode_make_tree by force

lemma bt_make_tree_inject [simp]:
  "bt_make_tree n l r = bt_make_tree n' l' r' \<longleftrightarrow>
   n = n' \<and> l = l' \<and> r = r'"
proof
  assume eq: "bt_make_tree n l r = bt_make_tree n' l' r'"
  from eq have
    "Node (tree_encode l) n (tree_encode r) =
     Node (tree_encode l') n' (tree_encode r')"
    by (metis tree_encode_make_tree)
  then have encoded:
    "tree_encode l = tree_encode l'" "n = n'"
    "tree_encode r = tree_encode r'"
    by auto
  have "l = l'" using tree_encode_inj encoded(1) by (rule injD)
  moreover have "r = r'" using tree_encode_inj encoded(3) by (rule injD)
  ultimately show "n = n' \<and> l = l' \<and> r = r'"
    using encoded(2) by blast
qed simp

definition bt_rec ::
  "'result \<Rightarrow>
   ('node \<Rightarrow> 'tree \<Rightarrow> 'result \<Rightarrow>
    'tree \<Rightarrow> 'result \<Rightarrow> 'result) \<Rightarrow>
   'tree \<Rightarrow> 'result"
where
  "bt_rec f1 f2 tr =
    rep_tree_fold f1
      (\<lambda>n l il r ir. f2 n (tree_decode l) il (tree_decode r) ir)
      (tree_encode tr)"

lemma bt_rec_empty [simp]: "bt_rec f1 f2 bt_empty = f1"
  by (simp add: bt_rec_def)

lemma bt_rec_make_tree [simp]:
  "bt_rec f1 f2 (bt_make_tree n l r) =
   f2 n l (bt_rec f1 f2 l) r (bt_rec f1 f2 r)"
  by (simp add: bt_rec_def)

definition bt_case ::
  "'result \<Rightarrow> ('node \<Rightarrow> 'tree \<Rightarrow> 'tree \<Rightarrow> 'result) \<Rightarrow>
   'tree \<Rightarrow> 'result"
where
  "bt_case f1 f2 = bt_rec f1 (\<lambda>n l _ r _. f2 n l r)"

lemma bt_case_empty [simp]: "bt_case f1 f2 bt_empty = f1"
  by (simp add: bt_case_def)

lemma bt_case_make_tree [simp]:
  "bt_case f1 f2 (bt_make_tree n l r) = f2 n l r"
  by (simp add: bt_case_def)

end

end
