theory BinaryTree
  imports "./OrdersDecFact" "./ListLib" SetsClass.SetsClass
    "AUXLib.BinaryTree_Algebra" "HOL-Library.Tree"
begin

unbundle proper_relation_syntax


locale NODE_SIG

locale BIN_TREE_SIG = NODE_SIG +
  binary_tree_algebra empty make_tree t_rec_tree
  for empty :: 'tree
    and make_tree :: "'node \<Rightarrow> 'tree \<Rightarrow> 'tree \<Rightarrow> 'tree"
    and t_rec_tree ::
      "'node tree \<Rightarrow>
       ('node \<Rightarrow> 'tree \<Rightarrow> 'node tree \<Rightarrow>
        'tree \<Rightarrow> 'node tree \<Rightarrow> 'node tree) \<Rightarrow>
       'tree \<Rightarrow> 'node tree"

context BIN_TREE_SIG
begin

lemma t_ind[case_names empty make_tree]:
  "P empty \<Longrightarrow>
   (\<And>n l r. P l \<Longrightarrow> P r \<Longrightarrow> P (make_tree n l r)) \<Longrightarrow>
   P tr"
  by (rule bt_ind)

lemma t_cases[case_names empty make_tree]:
  obtains (empty) "tr = empty"
    | (make_tree) n l r where "tr = make_tree n l r"
proof (cases "tree_encode tr")
  case Leaf
  have "tr = empty"
    using Leaf tree_decode_encode[of tr] by simp
  then show thesis by (rule empty)
next
  case (Node encoded_l n encoded_r)
  have "tr = make_tree n (tree_decode encoded_l) (tree_decode encoded_r)"
    using Node tree_decode_encode[of tr] by simp
  then show thesis by (rule make_tree)
qed

definition t_rec ::
  "'result \<Rightarrow>
   ('node \<Rightarrow> 'tree \<Rightarrow> 'result \<Rightarrow>
    'tree \<Rightarrow> 'result \<Rightarrow> 'result) \<Rightarrow>
   'tree \<Rightarrow> 'result"
where
  "t_rec = bt_rec"

definition t_rect ::
  "'result \<Rightarrow>
   ('node \<Rightarrow> 'tree \<Rightarrow> 'result \<Rightarrow>
    'tree \<Rightarrow> 'result \<Rightarrow> 'result) \<Rightarrow>
   'tree \<Rightarrow> 'result"
where
  "t_rect = bt_rec"

lemma t_rec_empty: "t_rec f1 f2 empty = f1"
  by (simp add: t_rec_def)

lemma t_rec_make_tree:
  "t_rec f1 f2 (make_tree n l r) =
   f2 n l (t_rec f1 f2 l) r (t_rec f1 f2 r)"
  by (simp add: t_rec_def)

lemma t_rect_empty: "t_rect f1 f2 empty = f1"
  by (simp add: t_rect_def)

lemma t_rect_make_tree:
  "t_rect f1 f2 (make_tree n l r) =
   f2 n l (t_rect f1 f2 l) r (t_rect f1 f2 r)"
  by (simp add: t_rect_def)

definition t_case ::
  "'result \<Rightarrow> ('node \<Rightarrow> 'tree \<Rightarrow> 'tree \<Rightarrow> 'result) \<Rightarrow>
   'tree \<Rightarrow> 'result" where
  "t_case f1 f2 = t_rec f1 (\<lambda>n l _ r _. f2 n l r)"

definition t_caset ::
  "'result \<Rightarrow> ('node \<Rightarrow> 'tree \<Rightarrow> 'tree \<Rightarrow> 'result) \<Rightarrow>
   'tree \<Rightarrow> 'result" where
  "t_caset f1 f2 = t_rect f1 (\<lambda>n l _ r _. f2 n l r)"

lemma t_case_empty: "t_case f1 f2 empty = f1"
  by (simp add: t_case_def t_rec_empty)

lemma t_case_make_tree:
  "t_case f1 f2 (make_tree n l r) = f2 n l r"
  by (simp add: t_case_def t_rec_make_tree)

lemma t_caset_empty: "t_caset f1 f2 empty = f1"
  by (simp add: t_caset_def t_rect_empty)

lemma t_caset_make_tree:
  "t_caset f1 f2 (make_tree n l r) = f2 n l r"
  by (simp add: t_caset_def t_rect_make_tree)

end

locale KEY_SIG = NODE_SIG +
  OrderedTypeFullDecFacts equivalent less compare eq_dec
  for equivalent :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and less :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and compare :: "'key \<Rightarrow> 'key \<Rightarrow> order_decision"
    and eq_dec :: "'key \<Rightarrow> 'key \<Rightarrow> bool" +
  fixes of_node :: "'node \<Rightarrow> 'key"

locale KEY_NOTAIION_SIG = KEY_SIG equivalent less compare eq_dec of_node
  for equivalent :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and less :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and compare :: "'key \<Rightarrow> 'key \<Rightarrow> order_decision"
    and eq_dec :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and of_node :: "'node \<Rightarrow> 'key"

context KEY_NOTAIION_SIG
begin

definition Sets_singleton_setoid :: "'key \<Rightarrow> 'key set" where
  "Sets_singleton_setoid k = {k0. equivalent k0 k}"

definition key_keys_lt :: "'key \<Rightarrow> 'key set \<Rightarrow> bool" where
  "key_keys_lt k1 ks2 \<longleftrightarrow> (\<forall>k2 \<in> ks2. less k1 k2)"

definition keys_key_lt :: "'key set \<Rightarrow> 'key \<Rightarrow> bool" where
  "keys_key_lt ks1 k2 \<longleftrightarrow> (\<forall>k1 \<in> ks1. less k1 k2)"

definition keys_keys_lt :: "'key set \<Rightarrow> 'key set \<Rightarrow> bool" where
  "keys_keys_lt ks1 ks2 \<longleftrightarrow>
    (\<forall>k1 \<in> ks1. \<forall>k2 \<in> ks2. less k1 k2)"

lemma Sets_singleton_setoid_congr:
  "Proper (equivalent \<Rightarrow>\<^sub>r (=)) Sets_singleton_setoid"
  using equivalent_equiv
  by (auto simp: Proper_def respectful_def Sets_singleton_setoid_def equivp_def reflp_def symp_def transp_def)

lemma keys_keys_lt_congr:
  "Proper ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) keys_keys_lt"
  by (simp add: Proper_def respectful_def)

lemma key_keys_lt_congr:
  "Proper (equivalent \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) key_keys_lt"
  unfolding Proper_def respectful_def key_keys_lt_def
  by (metis less_proper equivalent_refl)

lemma keys_key_lt_congr:
  "Proper ((=) \<Rightarrow>\<^sub>r (equivalent \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) keys_key_lt"
  unfolding Proper_def respectful_def keys_key_lt_def
  by (metis less_proper equivalent_refl)

lemma empty_set_keys_keys_lt: "keys_keys_lt {} ks"
  by (simp add: keys_keys_lt_def)

lemma keys_keys_lt_empty_set: "keys_keys_lt ks {}"
  by (simp add: keys_keys_lt_def)

lemma keys_keys_lt_union:
  "keys_keys_lt ks1 (ks2 \<union> ks3) \<longleftrightarrow>
   (keys_keys_lt ks1 ks2 \<and> keys_keys_lt ks1 ks3)"
  by (auto simp: keys_keys_lt_def)

lemma union_keys_keys_lt:
  "keys_keys_lt (ks1 \<union> ks2) ks3 \<longleftrightarrow>
   (keys_keys_lt ks1 ks3 \<and> keys_keys_lt ks2 ks3)"
  by (auto simp: keys_keys_lt_def)

lemma keys_keys_lt_intersect:
  "keys_keys_lt ks1 ks2 \<or> keys_keys_lt ks1 ks3 \<Longrightarrow>
   keys_keys_lt ks1 (ks2 \<inter> ks3)"
  by (auto simp: keys_keys_lt_def)

lemma intersect_keys_keys_lt_l:
  "keys_keys_lt ks1 ks3 \<Longrightarrow> keys_keys_lt (ks1 \<inter> ks2) ks3"
  by (auto simp: keys_keys_lt_def)

lemma intersect_keys_keys_lt_r:
  "keys_keys_lt ks2 ks3 \<Longrightarrow> keys_keys_lt (ks1 \<inter> ks2) ks3"
  by (auto simp: keys_keys_lt_def)

fun keys_union :: "'key set list \<Rightarrow> 'key set" where
  "keys_union [] = {}"
| "keys_union (ks # rest) = ks \<union> keys_union rest"

lemma keys_union_iff:
  "k \<in> keys_union kss \<longleftrightarrow> (\<exists>ks \<in> set kss. k \<in> ks)"
  by (induction kss; auto)

fun keys_list_lt :: "'key set list \<Rightarrow> bool" where
  "keys_list_lt [] = True"
| "keys_list_lt (ks # rest) =
    (keys_keys_lt ks (keys_union rest) \<and> keys_list_lt rest)"

lemma key_key_lt_iff:
  "less k1 k2 \<longleftrightarrow>
   keys_keys_lt (Sets_singleton_setoid k1) (Sets_singleton_setoid k2)"
proof
  assume less: "less k1 k2"
  show "keys_keys_lt (Sets_singleton_setoid k1) (Sets_singleton_setoid k2)"
    using less less_proper
    by (auto simp: keys_keys_lt_def Sets_singleton_setoid_def)
next
  assume ordered:
    "keys_keys_lt (Sets_singleton_setoid k1) (Sets_singleton_setoid k2)"
  show "less k1 k2"
    using ordered equivalent_refl
    by (auto simp: keys_keys_lt_def Sets_singleton_setoid_def)
qed

lemma keys_key_lt_iff:
  "keys_key_lt ks k \<longleftrightarrow>
   keys_keys_lt ks (Sets_singleton_setoid k)"
  using less_proper equivalent_refl equivalent_sym
  by (auto simp: Sets_singleton_setoid_def keys_key_lt_def keys_keys_lt_def;
      metis)

lemma key_keys_lt_iff:
  "key_keys_lt k ks \<longleftrightarrow>
   keys_keys_lt (Sets_singleton_setoid k) ks"
  using less_proper equivalent_refl equivalent_sym
  by (auto simp: Sets_singleton_setoid_def key_keys_lt_def keys_keys_lt_def;
      metis)

lemma keys_key_keys_lt_trans:
  assumes "keys_key_lt ks1 k2" "key_keys_lt k2 ks3"
  shows "keys_keys_lt ks1 ks3"
  using assms less_trans
  by (auto simp: keys_key_lt_def key_keys_lt_def keys_keys_lt_def)

lemma key_key_keys_lt_trans:
  assumes "less k1 k2" "key_keys_lt k2 ks3"
  shows "key_keys_lt k1 ks3"
  using assms less_trans by (auto simp: key_keys_lt_def)

lemma less_asym:
  "less x y \<Longrightarrow> \<not> less y x"
  using less_irrefl less_trans by blast

lemma equivalent_trans:
  "equivalent x y \<Longrightarrow> equivalent y z \<Longrightarrow> equivalent x z"
  using equivalent_equiv by (auto simp: equivp_def transp_def)

lemma keys_union_app:
  "keys_union (kss1 @ kss2) = keys_union kss1 \<union> keys_union kss2"
  by (induction kss1; auto)

lemma keys_list_lt_app_iff:
  "keys_list_lt (kss1 @ kss2) \<longleftrightarrow>
   (keys_list_lt kss1 \<and> keys_list_lt kss2 \<and>
    keys_keys_lt (keys_union kss1) (keys_union kss2))"
  by (induction kss1; auto simp: keys_union_app keys_keys_lt_union
      union_keys_keys_lt empty_set_keys_keys_lt)

lemma keys_sublist_lt:
  "keys_list_lt (kss1 @ kss2 @ kss3) \<Longrightarrow> keys_list_lt kss2"
  by (simp add: keys_list_lt_app_iff)

lemma keys_list_lt_replace_sublist:
  assumes replacement:
    "keys_list_lt kss2 \<Longrightarrow>
     keys_list_lt kss2' \<and> keys_union kss2 = keys_union kss2'"
    and source: "keys_list_lt (kss1 @ kss2 @ kss3)"
  shows "keys_list_lt (kss1 @ kss2' @ kss3)"
  using replacement source
  by (auto simp: keys_list_lt_app_iff keys_union_app keys_keys_lt_union)

lemma keys_list_lt_replace_1:
  "ks2 = ks2' \<Longrightarrow> keys_list_lt (kss1 @ ks2 # kss3) \<Longrightarrow>
   keys_list_lt (kss1 @ ks2' # kss3)"
  by simp

lemma keys_list_lt_len_2:
  "keys_list_lt [ks1, ks2] \<longleftrightarrow> keys_keys_lt ks1 ks2"
  by (simp add: keys_keys_lt_empty_set)

end

locale VALUE_SIG = NODE_SIG +
  fixes of_node :: "'node \<Rightarrow> 'value"
    and eq_dec :: "'value \<Rightarrow> 'value \<Rightarrow> bool"
  assumes value_eq_dec_spec: "eq_dec x y \<longleftrightarrow> x = y"

locale VALUE_NOTAIION_SIG = VALUE_SIG

locale BinaryTreeBasic = BIN_TREE_SIG empty make_tree t_rec_tree
  for empty :: 'tree
    and make_tree :: "'node \<Rightarrow> 'tree \<Rightarrow> 'tree \<Rightarrow> 'tree"
    and t_rec_tree ::
      "'node tree \<Rightarrow>
       ('node \<Rightarrow> 'tree \<Rightarrow> 'node tree \<Rightarrow>
        'tree \<Rightarrow> 'node tree \<Rightarrow> 'node tree) \<Rightarrow>
       'tree \<Rightarrow> 'node tree"
begin

definition elements :: "'tree \<Rightarrow> 'node list" where
  "elements tr = t_rect [] (\<lambda>n _ el _ er. n # el @ er) tr"

lemma elements_empty: "elements empty = []"
  by (simp add: elements_def t_rect_empty)

lemma elements_make_tree:
  "x \<in> set (elements (make_tree n l r)) \<longleftrightarrow>
    n = x \<or> x \<in> set (elements l) \<or> x \<in> set (elements r)"
  by (simp add: elements_def t_rect_make_tree eq_commute)

definition In :: "'node \<Rightarrow> 'tree \<Rightarrow> bool" where
  "In n tr \<longleftrightarrow> n \<in> set (elements tr)"

lemma not_in_empty: "\<not> In n empty"
  by (simp add: In_def elements_empty)

lemma in_empty_iff: "In n empty \<longleftrightarrow> False"
  by (simp add: In_def elements_empty)

lemma in_make_tree_iff:
  "In x (make_tree n l r) \<longleftrightarrow> n = x \<or> In x l \<or> In x r"
  by (simp add: In_def elements_make_tree)

lemma forall_in_empty:
  "(\<forall>n. In n empty \<longrightarrow> P n) \<longleftrightarrow> True"
  by (simp add: in_empty_iff)

lemma forall_in_make_tree:
  "(\<forall>x. In x (make_tree n l r) \<longrightarrow> P x) \<longleftrightarrow>
    P n \<and> (\<forall>x. In x l \<longrightarrow> P x) \<and>
      (\<forall>x. In x r \<longrightarrow> P x)"
  by (auto simp: in_make_tree_iff)

end

locale MAP_SIG = KEY_NOTAIION_SIG equivalent less compare key_eq_dec key_of +
  VALUE_SIG value_of value_eq_dec
  for equivalent :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and less :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and compare :: "'key \<Rightarrow> 'key \<Rightarrow> order_decision"
    and key_eq_dec :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and key_of :: "'node \<Rightarrow> 'key"
    and value_of :: "'node \<Rightarrow> 'value"
    and value_eq_dec :: "'value \<Rightarrow> 'value \<Rightarrow> bool"
begin

definition equiv ::
  "('key \<Rightarrow> 'value option) \<Rightarrow>
   ('key \<Rightarrow> 'value option) \<Rightarrow> bool" where
  "equiv m1 m2 \<longleftrightarrow> (\<forall>k. m1 k = m2 k)"

definition empty :: "'key \<Rightarrow> 'value option" where
  "empty _ = None"

definition singleton ::
  "'key \<Rightarrow> 'value \<Rightarrow> 'key \<Rightarrow> 'value option" where
  "singleton k0 v0 k = (if key_eq_dec k k0 then Some v0 else None)"

definition merge ::
  "('key \<Rightarrow> 'value option) \<Rightarrow>
   ('key \<Rightarrow> 'value option) \<Rightarrow> 'key \<Rightarrow> 'value option" where
  "merge m1 m2 k = (case (m1 k, m2 k) of
      (Some v, None) \<Rightarrow> Some v
    | (None, Some v) \<Rightarrow> Some v
    | (Some v1, Some v2) \<Rightarrow> (if value_eq_dec v1 v2 then Some v1 else None)
    | (None, None) \<Rightarrow> None)"

definition filter_lt where
  "filter_lt k0 m k = (if less k k0 then m k else None)"

definition filter_gt where
  "filter_gt k0 m k = (if less k0 k then m k else None)"

definition insert ::
  "'key \<Rightarrow> 'value \<Rightarrow> ('key \<Rightarrow> 'value option) \<Rightarrow>
   'key \<Rightarrow> 'value option" where
  "insert k0 v0 m k = (if key_eq_dec k k0 then Some v0 else m k)"

definition delete ::
  "'key \<Rightarrow> ('key \<Rightarrow> 'value option) \<Rightarrow>
   'key \<Rightarrow> 'value option" where
  "delete k0 m k = (if key_eq_dec k k0 then None else m k)"

definition domain :: "('key \<Rightarrow> 'value option) \<Rightarrow> 'key set" where
  "domain m = {k. m k \<noteq> None}"

end

locale MapFacts =
  MAP_SIG equivalent less compare key_eq_dec key_of value_of value_eq_dec
  for equivalent :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and less :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and compare :: "'key \<Rightarrow> 'key \<Rightarrow> order_decision"
    and key_eq_dec :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and key_of :: "'node \<Rightarrow> 'key"
    and value_of :: "'node \<Rightarrow> 'value"
    and value_eq_dec :: "'value \<Rightarrow> 'value \<Rightarrow> bool"

context MapFacts
begin

lemma empty_iff: "empty k = Some v \<longleftrightarrow> False"
  by (simp add: empty_def)

lemma single_iff:
  "singleton k v k0 = Some v0 \<longleftrightarrow>
   equivalent k0 k \<and> v0 = v"
  by (auto simp: singleton_def eq_dec_spec split: if_splits)

lemma merge_iff:
  assumes ordered: "keys_keys_lt (domain m1) (domain m2)"
  shows "merge m1 m2 k = Some v \<longleftrightarrow>
    (m1 k = Some v \<or> m2 k = Some v)"
proof -
  have no_both:
    "\<And>v1 v2. m1 k = Some v1 \<Longrightarrow> m2 k = Some v2 \<Longrightarrow> False"
  proof -
    fix v1 v2
    assume left: "m1 k = Some v1" and right: "m2 k = Some v2"
    have "less k k" using ordered left right
      unfolding keys_keys_lt_def domain_def by blast
    then show False using less_irrefl by blast
  qed
  show ?thesis
    by (cases "m1 k"; cases "m2 k";
        auto simp: merge_def value_eq_dec_spec dest: no_both)
qed

lemma filter_lt_iff:
  "filter_lt k0 m k = Some v \<longleftrightarrow>
   (m k = Some v \<and> less k k0)"
  by (auto simp: filter_lt_def split: if_splits)

lemma filter_gt_iff:
  "filter_gt k0 m k = Some v \<longleftrightarrow>
   (m k = Some v \<and> less k0 k)"
  by (auto simp: filter_gt_def split: if_splits)

lemma filter_lt_eq:
  "less k k0 \<Longrightarrow> filter_lt k0 m k = m k"
  by (simp add: filter_lt_def)

lemma filter_gt_eq:
  "less k0 k \<Longrightarrow> filter_gt k0 m k = m k"
  by (simp add: filter_gt_def)

lemma insert_iff:
  "insert k v m k0 = Some v0 \<longleftrightarrow>
   ((equivalent k0 k \<and> v0 = v) \<or>
    (\<not> equivalent k0 k \<and> m k0 = Some v0))"
  by (auto simp: insert_def eq_dec_spec split: if_splits)

lemma delete_iff:
  "delete k m k0 = Some v0 \<longleftrightarrow>
   (\<not> equivalent k0 k \<and> m k0 = Some v0)"
  by (auto simp: delete_def eq_dec_spec split: if_splits)

lemma empty_domain: "domain (empty :: 'key \<Rightarrow> 'value option) = {}"
  by (auto simp: domain_def empty_def)

lemma singleton_domain:
  "domain (singleton k v) = Sets_singleton_setoid k"
  by (rule set_eqI; auto simp: domain_def singleton_def
      Sets_singleton_setoid_def eq_dec_spec)

lemma merge_domain:
  assumes "keys_keys_lt (domain m1) (domain m2)"
  shows "domain (merge m1 m2) = domain m1 \<union> domain m2"
  using merge_iff[OF assms] by (auto simp: domain_def)

lemma insert_domain:
  "domain (insert k v m) = Sets_singleton_setoid k \<union> domain m"
  by (auto simp: domain_def insert_def Sets_singleton_setoid_def
      eq_dec_spec split: if_splits)

lemma delete_domain:
  "domain (delete k m) = domain m \<inter> - Sets_singleton_setoid k"
  by (auto simp: domain_def delete_def Sets_singleton_setoid_def
      eq_dec_spec equivalent_sym split: if_splits)

lemma domain_list_lt_merge:
  assumes source:
    "keys_list_lt (map domain (ms1 @ m2 # m3 # ms4))"
  shows "keys_list_lt (map domain (ms1 @ merge m2 m3 # ms4))"
proof -
  have normalized:
    "keys_list_lt (map domain ms1 @ [domain m2, domain m3] @ map domain ms4)"
    using source by simp
  have pair: "keys_list_lt [domain m2, domain m3]"
    by (rule keys_sublist_lt[OF normalized])
  have ordered: "keys_keys_lt (domain m2) (domain m3)"
    using pair by (simp add: keys_list_lt_len_2)
  have domains: "domain (merge m2 m3) = domain m2 \<union> domain m3"
    by (rule merge_domain[OF ordered])
  show ?thesis
    using source ordered
    by (simp add: keys_list_lt_app_iff domains keys_union_app
        keys_keys_lt_union union_keys_keys_lt keys_keys_lt_empty_set)
qed

lemma domain_list_lt_unmerge:
  assumes ordered: "keys_keys_lt (domain m2) (domain m3)"
    and source: "keys_list_lt (map domain (ms1 @ merge m2 m3 # ms4))"
  shows "keys_list_lt (map domain (ms1 @ m2 # m3 # ms4))"
proof -
  have domains: "domain (merge m2 m3) = domain m2 \<union> domain m3"
    by (rule merge_domain[OF ordered])
  show ?thesis
    using source ordered
    by (simp add: keys_list_lt_app_iff domains keys_union_app
        keys_keys_lt_union union_keys_keys_lt keys_keys_lt_empty_set)
qed

lemma domain_sublist_lt:
  "keys_list_lt (map domain (ms1 @ ms2 @ ms3)) \<Longrightarrow>
   keys_list_lt (map domain ms2)"
  by (simp add: keys_list_lt_app_iff)

end

locale SearchTree =
  BinaryTreeBasic bt_empty bt_make_tree t_rec_tree +
  KEY_NOTAIION_SIG equivalent less compare key_eq_dec key_of
  for bt_empty :: 'tree
    and bt_make_tree :: "'node \<Rightarrow> 'tree \<Rightarrow> 'tree \<Rightarrow> 'tree"
    and t_rec_tree ::
      "'node tree \<Rightarrow>
       ('node \<Rightarrow> 'tree \<Rightarrow> 'node tree \<Rightarrow>
        'tree \<Rightarrow> 'node tree \<Rightarrow> 'node tree) \<Rightarrow>
       'tree \<Rightarrow> 'node tree"
    and equivalent :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and less :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and compare :: "'key \<Rightarrow> 'key \<Rightarrow> order_decision"
    and key_eq_dec :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and key_of :: "'node \<Rightarrow> 'key"
begin

definition key_set :: "'tree \<Rightarrow> 'key set" where
  "key_set tr =
    keys_union (map Sets_singleton_setoid (map key_of (elements tr)))"

definition SearchTree :: "'tree \<Rightarrow> bool" where
  "SearchTree tr =
    t_rect True
      (\<lambda>n l Pl r Pr.
        keys_key_lt (key_set l) (key_of n) \<and>
        key_keys_lt (key_of n) (key_set r) \<and> Pl \<and> Pr) tr"

lemma SearchTree_empty: "SearchTree bt_empty"
  by (simp add: SearchTree_def t_rect_empty)

lemma SearchTree_make_tree:
  "SearchTree (bt_make_tree n l r) \<longleftrightarrow>
   keys_key_lt (key_set l) (key_of n) \<and>
   key_keys_lt (key_of n) (key_set r) \<and>
   SearchTree l \<and> SearchTree r"
  by (simp add: SearchTree_def t_rect_make_tree)

lemma key_set_equiv: "k \<in> key_set tr \<longleftrightarrow> k \<in> key_set tr"
  by simp

lemma key_set_empty: "key_set bt_empty = {}"
  by (auto simp: key_set_def elements_empty keys_union_iff)

lemma key_set_make_tree:
  "key_set (bt_make_tree n l r) =
   key_set l \<union> Sets_singleton_setoid (key_of n) \<union> key_set r"
  by (rule set_eqI)
    (auto simp: key_set_def keys_union_iff elements_make_tree)

lemma key_set_equivalent_closed:
  "equivalent q k \<Longrightarrow> k \<in> key_set tr \<Longrightarrow> q \<in> key_set tr"
proof -
  assume qk: "equivalent q k" and member: "k \<in> key_set tr"
  have union_member:
    "k \<in> keys_union (map Sets_singleton_setoid (map key_of (elements tr)))"
    using member unfolding key_set_def .
  from keys_union_iff[THEN iffD1, OF union_member]
  obtain ks where ks_in:
      "ks \<in> set (map Sets_singleton_setoid (map key_of (elements tr)))"
    and k_in: "k \<in> ks" by blast
  from ks_in obtain n where node: "n \<in> set (elements tr)"
    and ks: "ks = Sets_singleton_setoid (key_of n)"
    by auto
  have kn: "equivalent k (key_of n)"
    using k_in ks by (simp add: Sets_singleton_setoid_def)
  have qn: "equivalent q (key_of n)"
    by (rule equivalent_trans[OF qk kn])
  show ?thesis
    unfolding key_set_def
  proof (subst keys_union_iff, rule bexI)
    show "Sets_singleton_setoid (key_of n) \<in>
      set (map Sets_singleton_setoid (map key_of (elements tr)))"
      using node by simp
    show "q \<in> Sets_singleton_setoid (key_of n)"
      using qn by (simp add: Sets_singleton_setoid_def)
  qed
qed

lemma key_set_list_lt_make_tree:
  assumes tree: "SearchTree (bt_make_tree n l r)"
    and source: "keys_list_lt (kss1 @ key_set (bt_make_tree n l r) # kss2)"
  shows "keys_list_lt
    (kss1 @ key_set l # Sets_singleton_setoid (key_of n) # key_set r # kss2)"
proof -
  from tree have left: "keys_key_lt (key_set l) (key_of n)"
    and right: "key_keys_lt (key_of n) (key_set r)"
    by (simp_all add: SearchTree_make_tree)
  have across: "keys_keys_lt (key_set l) (key_set r)"
    by (rule keys_key_keys_lt_trans[OF left right])
  have local_order:
    "keys_list_lt [key_set l, Sets_singleton_setoid (key_of n), key_set r]"
    using left right across
    by (simp add: keys_key_lt_iff key_keys_lt_iff keys_keys_lt_union
        keys_keys_lt_empty_set)
  have union_eq:
    "keys_union [key_set (bt_make_tree n l r)] =
     keys_union [key_set l, Sets_singleton_setoid (key_of n), key_set r]"
    by (simp add: key_set_make_tree sup_assoc)
  have replacement:
    "keys_list_lt [key_set (bt_make_tree n l r)] \<Longrightarrow>
     keys_list_lt [key_set l, Sets_singleton_setoid (key_of n), key_set r] \<and>
     keys_union [key_set (bt_make_tree n l r)] =
       keys_union [key_set l, Sets_singleton_setoid (key_of n), key_set r]"
    using local_order union_eq by blast
  have source': "keys_list_lt (kss1 @ [key_set (bt_make_tree n l r)] @ kss2)"
    using source by simp
  have target':
    "keys_list_lt (kss1 @
      [key_set l, Sets_singleton_setoid (key_of n), key_set r] @ kss2)"
    by (rule keys_list_lt_replace_sublist[OF replacement source'])
  then show ?thesis by simp
qed

end

locale Abstraction =
  SearchTree bt_empty bt_make_tree t_rec_tree equivalent less compare key_eq_dec key_of +
  map: MapFacts equivalent less compare key_eq_dec key_of value_of value_eq_dec
  for bt_empty :: 'tree
    and bt_make_tree :: "'node \<Rightarrow> 'tree \<Rightarrow> 'tree \<Rightarrow> 'tree"
    and t_rec_tree ::
      "'node tree \<Rightarrow>
       ('node \<Rightarrow> 'tree \<Rightarrow> 'node tree \<Rightarrow>
        'tree \<Rightarrow> 'node tree \<Rightarrow> 'node tree) \<Rightarrow>
       'tree \<Rightarrow> 'node tree"
    and equivalent :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and less :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and compare :: "'key \<Rightarrow> 'key \<Rightarrow> order_decision"
    and key_eq_dec :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and key_of :: "'node \<Rightarrow> 'key"
    and value_of :: "'node \<Rightarrow> 'value"
    and value_eq_dec :: "'value \<Rightarrow> 'value \<Rightarrow> bool"
begin

definition tree_kv :: "'tree \<Rightarrow> 'key \<Rightarrow> 'value \<Rightarrow> bool" where
  "tree_kv tr k v \<longleftrightarrow>
    (\<exists>n. In n tr \<and> equivalent k (key_of n) \<and> v = value_of n)"

lemma tree_kv_empty: "\<not> tree_kv bt_empty k v"
  by (auto simp: tree_kv_def in_empty_iff)

lemma tree_kv_empty_iff: "tree_kv bt_empty k v \<longleftrightarrow> False"
  by (simp add: tree_kv_empty)

lemma tree_kv_make_tree_iff:
  "tree_kv (bt_make_tree n l r) k v \<longleftrightarrow>
   tree_kv l k v \<or>
   (equivalent k (key_of n) \<and> v = value_of n) \<or>
   tree_kv r k v"
  by (auto simp: tree_kv_def in_make_tree_iff)

lemma tree_kv_key_set:
  "tree_kv tr k v \<Longrightarrow> k \<in> key_set tr"
  unfolding tree_kv_def key_set_def
  by (auto simp: keys_union_iff Sets_singleton_setoid_def In_def)

lemma key_set_tree_kv:
  "k \<in> key_set tr \<longleftrightarrow> (\<exists>v. tree_kv tr k v)"
  unfolding tree_kv_def key_set_def
  by (auto simp: keys_union_iff Sets_singleton_setoid_def In_def)

definition Abs :: "'tree \<Rightarrow> ('key \<Rightarrow> 'value option) \<Rightarrow> bool" where
  "Abs tr m \<longleftrightarrow>
    (\<forall>k v. m k = Some v \<longleftrightarrow> tree_kv tr k v)"

lemma Abs_domain:
  "Abs tr m \<Longrightarrow> key_set tr = map.domain m"
  by (rule set_eqI)
    (auto simp: map.domain_def Abs_def key_set_tree_kv)

lemma Abs_empty: "Abs bt_empty map.empty"
  by (auto simp: Abs_def tree_kv_empty_iff map.empty_def)

lemma Abs_empty_inv:
  "Abs bt_empty m \<Longrightarrow> map.equiv m map.empty"
  unfolding Abs_def map.equiv_def map.empty_def
  by (intro allI; case_tac "m x"; auto simp: tree_kv_empty_iff)

lemma Abs_make_tree:
  assumes tree: "SearchTree (bt_make_tree n l r)"
    and left_abs: "Abs l ml" and right_abs: "Abs r mr"
  shows "Abs (bt_make_tree n l r)
    (map.merge (map.merge ml (map.singleton (key_of n) (value_of n))) mr)"
proof -
  have dl: "map.domain ml = key_set l" using Abs_domain[OF left_abs] by simp
  have dr: "map.domain mr = key_set r" using Abs_domain[OF right_abs] by simp
  have ds: "map.domain (map.singleton (key_of n) (value_of n)) =
      Sets_singleton_setoid (key_of n)"
    by (rule map.singleton_domain)
  from tree have left_order: "keys_key_lt (key_set l) (key_of n)"
    and right_order: "key_keys_lt (key_of n) (key_set r)"
    by (simp_all add: SearchTree_make_tree)
  have ordered_left:
    "keys_keys_lt (map.domain ml)
      (map.domain (map.singleton (key_of n) (value_of n)))"
    using left_order by (simp add: dl ds keys_key_lt_iff)
  have merged_domain:
    "map.domain (map.merge ml (map.singleton (key_of n) (value_of n))) =
     key_set l \<union> Sets_singleton_setoid (key_of n)"
    using map.merge_domain[OF ordered_left] by (simp add: dl ds)
  have left_right: "keys_keys_lt (key_set l) (key_set r)"
    by (rule keys_key_keys_lt_trans[OF left_order right_order])
  have ordered_right:
    "keys_keys_lt
      (map.domain (map.merge ml (map.singleton (key_of n) (value_of n))))
      (map.domain mr)"
    using left_right right_order
    by (simp add: merged_domain dr union_keys_keys_lt key_keys_lt_iff)
  show ?thesis
    unfolding Abs_def
  proof (intro allI)
    fix k v
    note outer = map.merge_iff[OF ordered_right, of k v]
    note inner = map.merge_iff[OF ordered_left, of k v]
    note single = map.single_iff[of "key_of n" "value_of n" k v]
    have l_abs: "ml k = Some v \<longleftrightarrow> tree_kv l k v"
      using left_abs unfolding Abs_def by blast
    have r_abs: "mr k = Some v \<longleftrightarrow> tree_kv r k v"
      using right_abs unfolding Abs_def by blast
    show "map.merge (map.merge ml (map.singleton (key_of n) (value_of n))) mr k = Some v
      \<longleftrightarrow> tree_kv (bt_make_tree n l r) k v"
      using outer inner single l_abs r_abs
      by (simp add: tree_kv_make_tree_iff; blast)
  qed
qed

lemma Abs_make_tree_revert:
  assumes tree: "SearchTree (bt_make_tree n l r)"
    and abstraction: "Abs (bt_make_tree n l r) m"
  shows "Abs l (map.filter_lt (key_of n) m) \<and>
    Abs r (map.filter_gt (key_of n) m) \<and>
    m (key_of n) = Some (value_of n)"
proof -
  from tree have left_order: "keys_key_lt (key_set l) (key_of n)"
    and right_order: "key_keys_lt (key_of n) (key_set r)"
    by (simp_all add: SearchTree_make_tree)
  have left_abs: "Abs l (map.filter_lt (key_of n) m)"
    unfolding Abs_def
  proof (intro allI)
    fix k v
    have whole: "m k = Some v \<longleftrightarrow>
      (tree_kv l k v \<or>
       (equivalent k (key_of n) \<and> v = value_of n) \<or>
       tree_kv r k v)"
      using abstraction unfolding Abs_def by (simp add: tree_kv_make_tree_iff)
    show "map.filter_lt (key_of n) m k = Some v \<longleftrightarrow> tree_kv l k v"
    proof
      assume hit: "map.filter_lt (key_of n) m k = Some v"
      then have mk: "m k = Some v" and lt: "less k (key_of n)"
        by (auto simp: map.filter_lt_def split: if_splits)
      from whole[THEN iffD1, OF mk] show "tree_kv l k v"
      proof (elim disjE)
        assume "tree_kv l k v" then show ?thesis .
      next
        assume root: "equivalent k (key_of n) \<and> v = value_of n"
        with less_not_equivalent[OF lt] show ?thesis by blast
      next
        assume right: "tree_kv r k v"
        have gt: "less (key_of n) k"
          using right_order tree_kv_key_set[OF right]
          unfolding key_keys_lt_def by blast
        with less_asym[OF lt] show ?thesis by blast
      qed
    next
      assume left: "tree_kv l k v"
      have lt: "less k (key_of n)"
        using left_order tree_kv_key_set[OF left]
        unfolding keys_key_lt_def by blast
      have "m k = Some v" using whole left by blast
      with lt show "map.filter_lt (key_of n) m k = Some v"
        by (simp add: map.filter_lt_def)
    qed
  qed
  have right_abs: "Abs r (map.filter_gt (key_of n) m)"
    unfolding Abs_def
  proof (intro allI)
    fix k v
    have whole: "m k = Some v \<longleftrightarrow>
      (tree_kv l k v \<or>
       (equivalent k (key_of n) \<and> v = value_of n) \<or>
       tree_kv r k v)"
      using abstraction unfolding Abs_def by (simp add: tree_kv_make_tree_iff)
    show "map.filter_gt (key_of n) m k = Some v \<longleftrightarrow> tree_kv r k v"
    proof
      assume hit: "map.filter_gt (key_of n) m k = Some v"
      then have mk: "m k = Some v" and gt: "less (key_of n) k"
        by (auto simp: map.filter_gt_def split: if_splits)
      from whole[THEN iffD1, OF mk] show "tree_kv r k v"
      proof (elim disjE)
        assume left: "tree_kv l k v"
        have lt: "less k (key_of n)"
          using left_order tree_kv_key_set[OF left]
          unfolding keys_key_lt_def by blast
        with less_asym[OF gt] show ?thesis by blast
      next
        assume root: "equivalent k (key_of n) \<and> v = value_of n"
        have "\<not> equivalent (key_of n) k"
          using less_not_equivalent[OF gt] .
        with root equivalent_sym show ?thesis by blast
      next
        assume "tree_kv r k v" then show ?thesis .
      qed
    next
      assume right: "tree_kv r k v"
      have gt: "less (key_of n) k"
        using right_order tree_kv_key_set[OF right]
        unfolding key_keys_lt_def by blast
      have "m k = Some v" using whole right by blast
      with gt show "map.filter_gt (key_of n) m k = Some v"
        by (simp add: map.filter_gt_def)
    qed
  qed
  have root: "m (key_of n) = Some (value_of n)"
    using abstraction equivalent_refl unfolding Abs_def
    by (simp add: tree_kv_make_tree_iff)
  show ?thesis using left_abs right_abs root by blast
qed

end

locale BinTreeLookup =
  Abstraction bt_empty bt_make_tree t_rec_tree equivalent less compare
    key_eq_dec key_of value_of value_eq_dec
  for bt_empty :: 'tree
    and bt_make_tree :: "'node \<Rightarrow> 'tree \<Rightarrow> 'tree \<Rightarrow> 'tree"
    and t_rec_tree ::
      "'node tree \<Rightarrow>
       ('node \<Rightarrow> 'tree \<Rightarrow> 'node tree \<Rightarrow>
        'tree \<Rightarrow> 'node tree \<Rightarrow> 'node tree) \<Rightarrow>
       'tree \<Rightarrow> 'node tree"
    and equivalent :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and less :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and compare :: "'key \<Rightarrow> 'key \<Rightarrow> order_decision"
    and key_eq_dec :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and key_of :: "'node \<Rightarrow> 'key"
    and value_of :: "'node \<Rightarrow> 'value"
    and value_eq_dec :: "'value \<Rightarrow> 'value \<Rightarrow> bool"
begin

definition look_up :: "'key \<Rightarrow> 'tree \<Rightarrow> 'value option" where
  "look_up key tr =
    t_rect None
      (\<lambda>n _ tr_l _ tr_r.
        case dec key (key_of n) of
          order_lt \<Rightarrow> tr_l
        | order_eq \<Rightarrow> Some (value_of n)
        | order_gt \<Rightarrow> tr_r) tr"

lemma look_up_empty: "look_up key bt_empty = None"
  by (simp add: look_up_def t_rect_empty)

lemma look_up_make_tree_lt:
  "less key (key_of n) \<Longrightarrow>
   look_up key (bt_make_tree n l r) = look_up key l"
proof -
  assume less: "less key (key_of n)"
  have "dec key (key_of n) = order_lt"
    using compare_spec less by (auto simp: dec_def)
  then show ?thesis by (simp add: look_up_def t_rect_make_tree)
qed

lemma look_up_make_tree_eq:
  "equivalent key (key_of n) \<Longrightarrow>
   look_up key (bt_make_tree n l r) = Some (value_of n)"
proof -
  assume equal: "equivalent key (key_of n)"
  have "dec key (key_of n) = order_eq"
    using compare_spec equal by (auto simp: dec_def)
  then show ?thesis by (simp add: look_up_def t_rect_make_tree)
qed

lemma look_up_make_tree_gt:
  "less (key_of n) key \<Longrightarrow>
   look_up key (bt_make_tree n l r) = look_up key r"
proof -
  assume greater: "less (key_of n) key"
  have "dec key (key_of n) = order_gt"
    using compare_spec greater by (auto simp: dec_def)
  then show ?thesis by (simp add: look_up_def t_rect_make_tree)
qed

lemma look_up_Correctness:
  assumes tree: "SearchTree tr" and abstraction: "Abs tr m"
    and proper: "\<And>k1 k2. equivalent k1 k2 \<Longrightarrow> m k1 = m k2"
  shows "look_up key tr = m key"
  using tree abstraction proper
proof (induction tr arbitrary: m key rule: t_ind)
  case empty
  have map_empty: "map.equiv m map.empty" by (rule Abs_empty_inv[OF empty.prems(2)])
  then show ?case by (simp add: look_up_empty map.equiv_def map.empty_def)
next
  case (make_tree n l r)
  from make_tree.prems(1) have tree_l: "SearchTree l" and tree_r: "SearchTree r"
    by (simp_all add: SearchTree_make_tree)
  from Abs_make_tree_revert[OF make_tree.prems(1,2)]
  have abs_l: "Abs l (map.filter_lt (key_of n) m)"
    and abs_r: "Abs r (map.filter_gt (key_of n) m)"
    and root: "m (key_of n) = Some (value_of n)"
    by blast+
  from dec_cases[of key "key_of n"] show ?case
  proof (elim disjE conjE)
    assume decision: "dec key (key_of n) = order_lt"
      and key_less: "less key (key_of n)"
    have filter_proper:
      "\<And>k1 k2. equivalent k1 k2 \<Longrightarrow>
       map.filter_lt (key_of n) m k1 = map.filter_lt (key_of n) m k2"
    proof -
      fix k1 k2
      assume eq: "equivalent k1 k2"
      have order_eq:
        "less k1 (key_of n) \<longleftrightarrow> less k2 (key_of n)"
        using less_proper[of k1 k2 "key_of n" "key_of n"]
          eq equivalent_refl by blast
      show "map.filter_lt (key_of n) m k1 = map.filter_lt (key_of n) m k2"
        using make_tree.prems(3)[OF eq] order_eq
        by (auto simp: map.filter_lt_def)
    qed
    have ih: "look_up key l = map.filter_lt (key_of n) m key"
      by (rule make_tree.IH(1)[OF tree_l abs_l filter_proper])
    show ?thesis using ih key_less
      by (simp add: look_up_make_tree_lt map.filter_lt_def)
  next
    assume decision: "dec key (key_of n) = order_gt"
      and key_greater: "less (key_of n) key"
    have filter_proper:
      "\<And>k1 k2. equivalent k1 k2 \<Longrightarrow>
       map.filter_gt (key_of n) m k1 = map.filter_gt (key_of n) m k2"
    proof -
      fix k1 k2
      assume eq: "equivalent k1 k2"
      have order_eq:
        "less (key_of n) k1 \<longleftrightarrow> less (key_of n) k2"
        using less_proper[of "key_of n" "key_of n" k1 k2]
          equivalent_refl eq by blast
      show "map.filter_gt (key_of n) m k1 = map.filter_gt (key_of n) m k2"
        using make_tree.prems(3)[OF eq] order_eq
        by (auto simp: map.filter_gt_def)
    qed
    have ih: "look_up key r = map.filter_gt (key_of n) m key"
      by (rule make_tree.IH(2)[OF tree_r abs_r filter_proper])
    show ?thesis using ih key_greater
      by (simp add: look_up_make_tree_gt map.filter_gt_def)
  next
    assume decision: "dec key (key_of n) = order_eq"
      and key_equal: "equivalent key (key_of n)"
    have "m key = m (key_of n)" by (rule make_tree.prems(3)[OF key_equal])
    with root key_equal show ?thesis by (simp add: look_up_make_tree_eq)
  qed
qed

end

locale BinTreeInsert =
  Abstraction bt_empty bt_make_tree t_rec_tree equivalent less compare
    key_eq_dec key_of value_of value_eq_dec
  for bt_empty :: 'tree
    and bt_make_tree :: "'node \<Rightarrow> 'tree \<Rightarrow> 'tree \<Rightarrow> 'tree"
    and t_rec_tree ::
      "'node tree \<Rightarrow>
       ('node \<Rightarrow> 'tree \<Rightarrow> 'node tree \<Rightarrow>
        'tree \<Rightarrow> 'node tree \<Rightarrow> 'node tree) \<Rightarrow>
       'tree \<Rightarrow> 'node tree"
    and equivalent :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and less :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and compare :: "'key \<Rightarrow> 'key \<Rightarrow> order_decision"
    and key_eq_dec :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and key_of :: "'node \<Rightarrow> 'key"
    and value_of :: "'node \<Rightarrow> 'value"
    and value_eq_dec :: "'value \<Rightarrow> 'value \<Rightarrow> bool"
begin

definition insert :: "'node \<Rightarrow> 'tree \<Rightarrow> 'tree" where
  "insert n0 tr =
    t_rect (bt_make_tree n0 bt_empty bt_empty)
      (\<lambda>n l tr_l r tr_r.
        case dec (key_of n0) (key_of n) of
          order_lt \<Rightarrow> bt_make_tree n tr_l r
        | order_eq \<Rightarrow> bt_make_tree n0 l r
        | order_gt \<Rightarrow> bt_make_tree n l tr_r) tr"

lemma insert_empty:
  "insert n bt_empty = bt_make_tree n bt_empty bt_empty"
  by (simp add: insert_def t_rect_empty)

lemma insert_make_tree_lt:
  "less (key_of n0) (key_of n) \<Longrightarrow>
   insert n0 (bt_make_tree n l r) = bt_make_tree n (insert n0 l) r"
proof -
  assume less: "less (key_of n0) (key_of n)"
  have "dec (key_of n0) (key_of n) = order_lt"
    using compare_spec less by (auto simp: dec_def)
  then show ?thesis by (simp add: insert_def t_rect_make_tree)
qed

lemma insert_make_tree_eq:
  "equivalent (key_of n0) (key_of n) \<Longrightarrow>
   insert n0 (bt_make_tree n l r) = bt_make_tree n0 l r"
proof -
  assume equal: "equivalent (key_of n0) (key_of n)"
  have "dec (key_of n0) (key_of n) = order_eq"
    using compare_spec equal by (auto simp: dec_def)
  then show ?thesis by (simp add: insert_def t_rect_make_tree)
qed

lemma insert_make_tree_gt:
  "less (key_of n) (key_of n0) \<Longrightarrow>
   insert n0 (bt_make_tree n l r) = bt_make_tree n l (insert n0 r)"
proof -
  assume greater: "less (key_of n) (key_of n0)"
  have "dec (key_of n0) (key_of n) = order_gt"
    using compare_spec greater by (auto simp: dec_def)
  then show ?thesis by (simp add: insert_def t_rect_make_tree)
qed

lemma insert_key_set:
  "key_set (insert n0 tr) = Sets_singleton_setoid (key_of n0) \<union> key_set tr"
proof (induction tr rule: t_ind)
  case empty
  show ?case by (simp add: insert_empty key_set_empty key_set_make_tree)
next
  case (make_tree n l r)
  consider (less) "less (key_of n0) (key_of n)" |
    (equal) "equivalent (key_of n0) (key_of n)" |
    (greater) "less (key_of n) (key_of n0)"
    using lt_total[of "key_of n0" "key_of n"] by blast
  then show ?case
  proof cases
    case less
    show ?thesis using make_tree.IH less
      by (simp add: insert_make_tree_lt key_set_make_tree sup_assoc sup_left_commute)
  next
    case equal
    have singleton:
      "Sets_singleton_setoid (key_of n0) = Sets_singleton_setoid (key_of n)"
      by (rule Sets_singleton_setoid_congr[proper_rule, OF equal])
    show ?thesis using equal singleton
      by (simp add: insert_make_tree_eq key_set_make_tree sup_assoc sup_left_commute)
  next
    case greater
    show ?thesis using make_tree.IH greater
      by (simp add: insert_make_tree_gt key_set_make_tree sup_assoc sup_left_commute)
  qed
qed

lemma insert_SearchTree:
  "SearchTree tr \<Longrightarrow> SearchTree (insert n0 tr)"
proof (induction tr rule: t_ind)
  case empty
  show ?case
    by (simp add: insert_empty SearchTree_make_tree key_set_empty
        SearchTree_empty keys_key_lt_def key_keys_lt_def)
next
  case (make_tree n l r)
  from make_tree.prems have left_order: "keys_key_lt (key_set l) (key_of n)"
    and right_order: "key_keys_lt (key_of n) (key_set r)"
    and left_tree: "SearchTree l" and right_tree: "SearchTree r"
    by (simp_all add: SearchTree_make_tree)
  consider (less) "less (key_of n0) (key_of n)" |
    (equal) "equivalent (key_of n0) (key_of n)" |
    (greater) "less (key_of n) (key_of n0)"
    using lt_total[of "key_of n0" "key_of n"] by blast
  then show ?case
  proof cases
    case less
    have inserted_left: "SearchTree (insert n0 l)"
      by (rule make_tree.IH(1)[OF left_tree])
    have order_left: "keys_key_lt (key_set (insert n0 l)) (key_of n)"
      using left_order less insert_key_set[of n0 l]
      by (auto simp: keys_key_lt_def Sets_singleton_setoid_def;
          metis less_proper equivalent_refl equivalent_sym)
    show ?thesis using less order_left right_order inserted_left right_tree
      by (simp add: insert_make_tree_lt SearchTree_make_tree)
  next
    case equal
    have left_new: "keys_key_lt (key_set l) (key_of n0)"
      using keys_key_lt_congr[proper_rule, OF refl equivalent_sym[OF equal]] left_order by blast
    have right_new: "key_keys_lt (key_of n0) (key_set r)"
      using key_keys_lt_congr[proper_rule, OF equal refl] right_order by blast
    show ?thesis using equal left_new right_new left_tree right_tree
      by (simp add: insert_make_tree_eq SearchTree_make_tree)
  next
    case greater
    have inserted_right: "SearchTree (insert n0 r)"
      by (rule make_tree.IH(2)[OF right_tree])
    have order_right: "key_keys_lt (key_of n) (key_set (insert n0 r))"
      using right_order greater insert_key_set[of n0 r]
      by (auto simp: key_keys_lt_def Sets_singleton_setoid_def;
          metis less_proper equivalent_refl equivalent_sym)
    show ?thesis using greater left_order order_right left_tree inserted_right
      by (simp add: insert_make_tree_gt SearchTree_make_tree)
  qed
qed

lemma insert_tree_kv_aux:
  assumes tree: "SearchTree tr"
  shows "tree_kv (insert n0 tr) q w \<longleftrightarrow>
    ((equivalent q (key_of n0) \<and> w = value_of n0) \<or>
     (\<not> equivalent q (key_of n0) \<and> tree_kv tr q w))"
  using tree
proof (induction tr rule: t_ind)
  case empty
  show ?case using equivalent_refl
    by (simp add: insert_empty tree_kv_empty_iff tree_kv_make_tree_iff)
next
  case (make_tree n l r)
  from make_tree.prems have left_order: "keys_key_lt (key_set l) (key_of n)"
    and right_order: "key_keys_lt (key_of n) (key_set r)"
    and left_tree: "SearchTree l" and right_tree: "SearchTree r"
    by (simp_all add: SearchTree_make_tree)
  consider (less) "less (key_of n0) (key_of n)" |
    (equal) "equivalent (key_of n0) (key_of n)" |
    (greater) "less (key_of n) (key_of n0)"
    using lt_total[of "key_of n0" "key_of n"] by blast
  then show ?case
  proof cases
    case less
    have root_ne:
      "equivalent q (key_of n) \<Longrightarrow> \<not> equivalent q (key_of n0)"
      using less less_not_equivalent equivalent_sym equivalent_trans by blast
    have right_ne:
      "tree_kv r q w \<Longrightarrow> \<not> equivalent q (key_of n0)"
      using right_order tree_kv_key_set less less_trans less_not_equivalent
        equivalent_sym equivalent_trans
      unfolding key_keys_lt_def by blast
    show ?thesis using less make_tree.IH(1)[OF left_tree] root_ne right_ne
      by (auto simp: insert_make_tree_lt tree_kv_make_tree_iff)
  next
    case equal
    have eq_swap:
      "equivalent q (key_of n0) \<longleftrightarrow> equivalent q (key_of n)"
      using equal equivalent_sym equivalent_trans by blast
    have left_ne:
      "tree_kv l q w \<Longrightarrow> \<not> equivalent q (key_of n0)"
      using left_order tree_kv_key_set less_not_equivalent eq_swap
      unfolding keys_key_lt_def by blast
    have right_ne:
      "tree_kv r q w \<Longrightarrow> \<not> equivalent q (key_of n0)"
      using right_order tree_kv_key_set less_not_equivalent equivalent_sym eq_swap
      unfolding key_keys_lt_def by blast
    show ?thesis using equal eq_swap left_ne right_ne
      by (auto simp: insert_make_tree_eq tree_kv_make_tree_iff)
  next
    case greater
    have root_ne:
      "equivalent q (key_of n) \<Longrightarrow> \<not> equivalent q (key_of n0)"
      using greater less_not_equivalent equivalent_sym equivalent_trans by blast
    have left_ne:
      "tree_kv l q w \<Longrightarrow> \<not> equivalent q (key_of n0)"
      using left_order tree_kv_key_set greater less_trans less_not_equivalent
        equivalent_sym equivalent_trans
      unfolding keys_key_lt_def by blast
    show ?thesis using greater make_tree.IH(2)[OF right_tree] root_ne left_ne
      by (auto simp: insert_make_tree_gt tree_kv_make_tree_iff)
  qed
qed

lemma insert_Abs:
  assumes tree: "SearchTree tr" and abstraction: "Abs tr m"
  shows "Abs (insert n0 tr) (map.insert (key_of n0) (value_of n0) m)"
  unfolding Abs_def
proof (intro allI)
  fix q w
  have old: "m q = Some w \<longleftrightarrow> tree_kv tr q w"
    using abstraction unfolding Abs_def by blast
  show "map.insert (key_of n0) (value_of n0) m q = Some w \<longleftrightarrow>
    tree_kv (insert n0 tr) q w"
    using map.insert_iff old insert_tree_kv_aux[OF tree, of n0 q w] by blast
qed

end

locale BinTreeDelete =
  Abstraction bt_empty bt_make_tree t_rec_tree equivalent less compare
    key_eq_dec key_of value_of value_eq_dec
  for bt_empty :: 'tree
    and bt_make_tree :: "'node \<Rightarrow> 'tree \<Rightarrow> 'tree \<Rightarrow> 'tree"
    and t_rec_tree ::
      "'node tree \<Rightarrow>
       ('node \<Rightarrow> 'tree \<Rightarrow> 'node tree \<Rightarrow>
        'tree \<Rightarrow> 'node tree \<Rightarrow> 'node tree) \<Rightarrow>
       'tree \<Rightarrow> 'node tree"
    and equivalent :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and less :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and compare :: "'key \<Rightarrow> 'key \<Rightarrow> order_decision"
    and key_eq_dec :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and key_of :: "'node \<Rightarrow> 'key"
    and value_of :: "'node \<Rightarrow> 'value"
    and value_eq_dec :: "'value \<Rightarrow> 'value \<Rightarrow> bool"
begin

definition tree_pre_merge :: "'tree \<Rightarrow> 'tree \<Rightarrow> 'tree" where
  "tree_pre_merge tr1 =
    (BIN_TREE_SIG.t_rect bt_empty bt_make_tree t_rec_tree
      (id :: 'tree \<Rightarrow> 'tree)
      (\<lambda>n l _ r merge_r tr. bt_make_tree n l (merge_r tr)) tr1
      :: 'tree \<Rightarrow> 'tree)"

definition delete :: "'key \<Rightarrow> 'tree \<Rightarrow> 'tree" where
  "delete key tr =
    t_rect bt_empty
      (\<lambda>n l deleted_l r deleted_r.
        case dec key (key_of n) of
          order_lt \<Rightarrow> bt_make_tree n deleted_l r
        | order_eq \<Rightarrow> tree_pre_merge l r
        | order_gt \<Rightarrow> bt_make_tree n l deleted_r) tr"

lemma tree_pre_merge_empty:
  "tree_pre_merge bt_empty tr = tr"
  by (simp add: tree_pre_merge_def t_rect_empty)

lemma tree_pre_merge_maketree:
  "tree_pre_merge (bt_make_tree n l r) tr =
   bt_make_tree n l (tree_pre_merge r tr)"
  by (simp add: tree_pre_merge_def t_rect_make_tree)

lemma tree_pre_merge_key_set:
  "key_set (tree_pre_merge tr1 tr2) = key_set tr1 \<union> key_set tr2"
proof (induction tr1 rule: t_ind)
  case empty
  show ?case by (simp add: tree_pre_merge_empty key_set_empty)
next
  case (make_tree n l r)
  show ?case using make_tree.IH(2)
    by (simp add: tree_pre_merge_maketree key_set_make_tree sup_assoc)
qed

lemma delete_empty: "delete key bt_empty = bt_empty"
  by (simp add: delete_def t_rect_empty)

lemma delete_make_tree_lt:
  "less key (key_of n) \<Longrightarrow>
   delete key (bt_make_tree n l r) = bt_make_tree n (delete key l) r"
proof -
  assume less: "less key (key_of n)"
  have "dec key (key_of n) = order_lt"
    using compare_spec less by (auto simp: dec_def)
  then show ?thesis by (simp add: delete_def t_rect_make_tree)
qed

lemma delete_make_tree_eq:
  "equivalent key (key_of n) \<Longrightarrow>
   delete key (bt_make_tree n l r) = tree_pre_merge l r"
proof -
  assume equal: "equivalent key (key_of n)"
  have "dec key (key_of n) = order_eq"
    using compare_spec equal by (auto simp: dec_def)
  then show ?thesis by (simp add: delete_def t_rect_make_tree)
qed

lemma delete_make_tree_gt:
  "less (key_of n) key \<Longrightarrow>
   delete key (bt_make_tree n l r) = bt_make_tree n l (delete key r)"
proof -
  assume greater: "less (key_of n) key"
  have "dec key (key_of n) = order_gt"
    using compare_spec greater by (auto simp: dec_def)
  then show ?thesis by (simp add: delete_def t_rect_make_tree)
qed

lemma tree_pre_merge_tree_kv_aux:
  "tree_kv tr1 k v \<or> tree_kv tr2 k v \<longleftrightarrow>
   tree_kv (tree_pre_merge tr1 tr2) k v"
proof (induction tr1 rule: t_ind)
  case empty
  show ?case by (simp add: tree_pre_merge_empty tree_kv_empty_iff)
next
  case (make_tree n l r)
  show ?case using make_tree.IH(2)
    by (auto simp: tree_pre_merge_maketree tree_kv_make_tree_iff)
qed

lemma delete_tree_kv_aux:
  assumes tree: "SearchTree tr"
  shows "tree_kv (delete key tr) q v \<longleftrightarrow>
    (\<not> equivalent q key \<and> tree_kv tr q v)"
  using tree
proof (induction tr rule: t_ind)
  case empty
  show ?case by (simp add: delete_empty tree_kv_empty_iff)
next
  case (make_tree n l r)
  from make_tree.prems have left_order: "keys_key_lt (key_set l) (key_of n)"
    and right_order: "key_keys_lt (key_of n) (key_set r)"
    and left_tree: "SearchTree l" and right_tree: "SearchTree r"
    by (simp_all add: SearchTree_make_tree)
  consider (less) "less key (key_of n)" |
    (equal) "equivalent key (key_of n)" |
    (greater) "less (key_of n) key"
    using lt_total[of key "key_of n"] by blast
  then show ?case
  proof cases
    case less
    have root_ne:
      "equivalent q (key_of n) \<Longrightarrow> \<not> equivalent q key"
      using less less_not_equivalent equivalent_sym equivalent_trans by blast
    have right_ne:
      "tree_kv r q v \<Longrightarrow> \<not> equivalent q key"
      using right_order tree_kv_key_set less less_trans less_not_equivalent
        equivalent_sym equivalent_trans
      unfolding key_keys_lt_def by blast
    show ?thesis using less make_tree.IH(1)[OF left_tree] root_ne right_ne
      by (auto simp: delete_make_tree_lt tree_kv_make_tree_iff)
  next
    case equal
    have eq_swap: "equivalent q key \<longleftrightarrow> equivalent q (key_of n)"
      using equal equivalent_sym equivalent_trans by blast
    have left_ne: "tree_kv l q v \<Longrightarrow> \<not> equivalent q key"
      using left_order tree_kv_key_set less_not_equivalent eq_swap
      unfolding keys_key_lt_def by blast
    have right_ne: "tree_kv r q v \<Longrightarrow> \<not> equivalent q key"
      using right_order tree_kv_key_set less_not_equivalent equivalent_sym eq_swap
      unfolding key_keys_lt_def by blast
    have merged:
      "tree_kv (tree_pre_merge l r) q v \<longleftrightarrow>
       tree_kv l q v \<or> tree_kv r q v"
      using tree_pre_merge_tree_kv_aux[of l q v r] by blast
    show ?thesis
      using eq_swap left_ne right_ne merged
      by (simp only: delete_make_tree_eq[OF equal] tree_kv_make_tree_iff;
          blast)
  next
    case greater
    have root_ne:
      "equivalent q (key_of n) \<Longrightarrow> \<not> equivalent q key"
      using greater less_not_equivalent equivalent_sym equivalent_trans by blast
    have left_ne:
      "tree_kv l q v \<Longrightarrow> \<not> equivalent q key"
      using left_order tree_kv_key_set greater less_trans less_not_equivalent
        equivalent_sym equivalent_trans
      unfolding keys_key_lt_def by blast
    show ?thesis using greater make_tree.IH(2)[OF right_tree] root_ne left_ne
      by (auto simp: delete_make_tree_gt tree_kv_make_tree_iff)
  qed
qed

lemma delete_key_set:
  "SearchTree tr \<Longrightarrow>
   key_set (delete key tr) = - Sets_singleton_setoid key \<inter> key_set tr"
  by (rule set_eqI)
    (auto simp: key_set_tree_kv delete_tree_kv_aux
      Sets_singleton_setoid_def)

lemma tree_pre_merge_SearchTree:
  assumes ordered: "keys_keys_lt (key_set tr1) (key_set tr2)"
    and left_tree: "SearchTree tr1" and right_tree: "SearchTree tr2"
  shows "SearchTree (tree_pre_merge tr1 tr2)"
  using ordered left_tree
proof (induction tr1 rule: t_ind)
  case empty
  show ?case using right_tree by (simp add: tree_pre_merge_empty)
next
  case (make_tree n l r)
  from make_tree.prems(2) have l_ord: "keys_key_lt (key_set l) (key_of n)"
    and r_ord: "key_keys_lt (key_of n) (key_set r)"
    and l_tree: "SearchTree l" and r_tree: "SearchTree r"
    by (simp_all add: SearchTree_make_tree)
  from make_tree.prems(1) have node_to_right:
    "key_keys_lt (key_of n) (key_set tr2)"
    using equivalent_refl
    by (auto simp: keys_keys_lt_def key_set_make_tree key_keys_lt_def
        Sets_singleton_setoid_def)
  have merged_order:
    "key_keys_lt (key_of n) (key_set (tree_pre_merge r tr2))"
  proof -
    have "key_set (tree_pre_merge r tr2) = key_set r \<union> key_set tr2"
      by (rule tree_pre_merge_key_set)
    with r_ord node_to_right show ?thesis
      unfolding key_keys_lt_def by blast
  qed
  have tail_order: "keys_keys_lt (key_set r) (key_set tr2)"
    using make_tree.prems(1)
    by (auto simp: keys_keys_lt_def key_set_make_tree)
  have tail_tree: "SearchTree (tree_pre_merge r tr2)"
    by (rule make_tree.IH(2)[OF tail_order r_tree])
  show ?case using l_ord merged_order l_tree tail_tree
    by (simp add: tree_pre_merge_maketree SearchTree_make_tree)
qed

lemma delete_SearchTree:
  "SearchTree tr \<Longrightarrow> SearchTree (delete key tr)"
proof (induction tr rule: t_ind)
  case empty
  show ?case by (simp add: delete_empty SearchTree_empty)
next
  case (make_tree n l r)
  from make_tree.prems have left_order: "keys_key_lt (key_set l) (key_of n)"
    and right_order: "key_keys_lt (key_of n) (key_set r)"
    and left_tree: "SearchTree l" and right_tree: "SearchTree r"
    by (simp_all add: SearchTree_make_tree)
  consider (less) "less key (key_of n)" |
    (equal) "equivalent key (key_of n)" |
    (greater) "less (key_of n) key"
    using lt_total[of key "key_of n"] by blast
  then show ?case
  proof cases
    case less
    have reduced: "SearchTree (delete key l)" by (rule make_tree.IH(1)[OF left_tree])
    have order: "keys_key_lt (key_set (delete key l)) (key_of n)"
      using left_order delete_key_set[OF left_tree, of key]
      by (auto simp: keys_key_lt_def)
    show ?thesis using less order right_order reduced right_tree
      by (simp add: delete_make_tree_lt SearchTree_make_tree)
  next
    case equal
    have across: "keys_keys_lt (key_set l) (key_set r)"
      by (rule keys_key_keys_lt_trans[OF left_order right_order])
    show ?thesis using equal
      by (simp add: delete_make_tree_eq
          tree_pre_merge_SearchTree[OF across left_tree right_tree])
  next
    case greater
    have reduced: "SearchTree (delete key r)" by (rule make_tree.IH(2)[OF right_tree])
    have order: "key_keys_lt (key_of n) (key_set (delete key r))"
      using right_order delete_key_set[OF right_tree, of key]
      by (auto simp: key_keys_lt_def)
    show ?thesis using greater left_order order left_tree reduced
      by (simp add: delete_make_tree_gt SearchTree_make_tree)
  qed
qed

lemma tree_pre_merge_Abs:
  assumes ordered: "keys_keys_lt (key_set tr1) (key_set tr2)"
    and tree1: "SearchTree tr1" and tree2: "SearchTree tr2"
    and abs1: "Abs tr1 m1" and abs2: "Abs tr2 m2"
  shows "Abs (tree_pre_merge tr1 tr2) (map.merge m1 m2)"
proof -
  have d1: "map.domain m1 = key_set tr1" using Abs_domain[OF abs1] by simp
  have d2: "map.domain m2 = key_set tr2" using Abs_domain[OF abs2] by simp
  have map_order: "keys_keys_lt (map.domain m1) (map.domain m2)"
    using ordered by (simp add: d1 d2)
  show ?thesis
    unfolding Abs_def
  proof (intro allI)
    fix k v
    have a1: "m1 k = Some v \<longleftrightarrow> tree_kv tr1 k v"
      using abs1 unfolding Abs_def by blast
    have a2: "m2 k = Some v \<longleftrightarrow> tree_kv tr2 k v"
      using abs2 unfolding Abs_def by blast
    show "map.merge m1 m2 k = Some v \<longleftrightarrow>
      tree_kv (tree_pre_merge tr1 tr2) k v"
      using map.merge_iff[OF map_order, of k v] a1 a2 tree_pre_merge_tree_kv_aux
      by blast
  qed
qed

lemma tree_pre_merge_tree_kv:
  "tree_kv tr1 k v \<or> tree_kv tr2 k v \<longleftrightarrow>
   tree_kv (tree_pre_merge tr1 tr2) k v"
  by (rule tree_pre_merge_tree_kv_aux)

lemma delete_Abs:
  assumes tree: "SearchTree tr" and abstraction: "Abs tr m"
  shows "Abs (delete key tr) (map.delete key m)"
  unfolding Abs_def
proof (intro allI)
  fix q v
  have old: "m q = Some v \<longleftrightarrow> tree_kv tr q v"
    using abstraction unfolding Abs_def by blast
  show "map.delete key m q = Some v \<longleftrightarrow>
    tree_kv (delete key tr) q v"
    using map.delete_iff old delete_tree_kv_aux[OF tree, of key q v] by blast
qed

end

context BinTreeDelete
begin

definition delete_min :: "'tree \<Rightarrow> 'tree" where
  "delete_min tr =
    BIN_TREE_SIG.t_rect bt_empty bt_make_tree t_rec_tree bt_empty
      (\<lambda>n l deleted_l r _.
        BIN_TREE_SIG.t_case bt_empty bt_make_tree t_rec_tree
          r (\<lambda>_ _ _. bt_make_tree n deleted_l r) l) tr"

definition min_node :: "'node \<Rightarrow> 'tree \<Rightarrow> 'node" where
  "min_node n0 tr =
    BIN_TREE_SIG.t_rect bt_empty bt_make_tree t_rec_tree n0
      (\<lambda>n l min_l _ _.
        BIN_TREE_SIG.t_case bt_empty bt_make_tree t_rec_tree
          n (\<lambda>_ _ _. min_l) l) tr"

definition swap_delete :: "'key \<Rightarrow> 'tree \<Rightarrow> 'tree" where
  "swap_delete key tr =
    BIN_TREE_SIG.t_rect bt_empty bt_make_tree t_rec_tree bt_empty
      (\<lambda>n l swapped_l r swapped_r.
        case dec key (key_of n) of
          order_lt \<Rightarrow> bt_make_tree n swapped_l r
        | order_gt \<Rightarrow> bt_make_tree n l swapped_r
        | order_eq \<Rightarrow>
            BIN_TREE_SIG.t_case bt_empty bt_make_tree t_rec_tree l
              (\<lambda>_ _ _.
                BIN_TREE_SIG.t_case bt_empty bt_make_tree t_rec_tree r
                  (\<lambda>_ _ _.
                    bt_make_tree (min_node n r) l (delete_min r)) l)
              r) tr"

lemma delete_min_empty: "delete_min bt_empty = bt_empty"
  by (simp add: delete_min_def t_rect_empty)

lemma min_node_empty: "min_node n bt_empty = n"
  by (simp add: min_node_def t_rect_empty)

lemma delete_min_size_1:
  "delete_min (bt_make_tree n bt_empty r) = r"
  by (simp add: delete_min_def t_rect_make_tree t_case_empty)

lemma delete_min_make_tree:
  "delete_min (bt_make_tree n0 (bt_make_tree n1 l1 r1) r0) =
   bt_make_tree n0 (delete_min (bt_make_tree n1 l1 r1)) r0"
  by (simp add: delete_min_def t_rect_make_tree t_case_make_tree)

lemma min_node_size_1:
  "min_node n (bt_make_tree n0 bt_empty r) = n0"
  by (simp add: min_node_def t_rect_make_tree t_case_empty)

lemma min_node_make_tree:
  "min_node n (bt_make_tree n0 (bt_make_tree n1 l1 r1) r) =
   min_node n (bt_make_tree n1 l1 r1)"
  by (simp add: min_node_def t_rect_make_tree t_case_make_tree)

lemma min_node_same_def:
  "min_node n0 (bt_make_tree n l r) = min_node n1 (bt_make_tree n l r)"
proof (induction l arbitrary: n0 n1 n r rule: t_ind)
  case empty
  show ?case by (simp add: min_node_size_1)
next
  case (make_tree ln ll lr)
  show ?case by (simp add: min_node_make_tree make_tree.IH)
qed

lemma min_node_in_tree:
  "key_of (min_node n0 (bt_make_tree n l r)) \<in>
   key_set (bt_make_tree n l r)"
proof (induction l arbitrary: n0 n r rule: t_ind)
  case empty
  show ?case using equivalent_refl
    by (auto simp: min_node_size_1 key_set_make_tree
        Sets_singleton_setoid_def)
next
  case (make_tree ln ll lr)
  have inner:
    "key_of (min_node n0 (bt_make_tree ln ll lr)) \<in>
     key_set (bt_make_tree ln ll lr)"
    by (rule make_tree.IH(1))
  show ?case using inner
    by (simp add: min_node_make_tree key_set_make_tree)
qed

lemma min_node_set_in_tree:
  "Sets_singleton_setoid (key_of (min_node n0 (bt_make_tree n l r)))
   \<subseteq> key_set (bt_make_tree n l r)"
  using min_node_in_tree
  by (auto simp: Sets_singleton_setoid_def intro: key_set_equivalent_closed)

lemma min_node_lt:
  assumes tree: "SearchTree (bt_make_tree n l r)"
  shows "key_keys_lt (key_of (min_node n0 (bt_make_tree n l r)))
    (key_set (delete_min (bt_make_tree n l r)))"
  using tree
proof (induction l arbitrary: n0 n r rule: t_ind)
  case empty
  from empty.prems have root_right: "key_keys_lt (key_of n) (key_set r)"
    by (simp add: SearchTree_make_tree)
  show ?case using root_right
    by (simp add: min_node_size_1 delete_min_size_1)
next
  case (make_tree ln ll lr)
  from make_tree.prems have left_order:
      "keys_key_lt (key_set (bt_make_tree ln ll lr)) (key_of n)"
    and root_right: "key_keys_lt (key_of n) (key_set r)"
    and left_tree: "SearchTree (bt_make_tree ln ll lr)"
    by (simp_all add: SearchTree_make_tree)
  have ih:
    "key_keys_lt (key_of (min_node n0 (bt_make_tree ln ll lr)))
      (key_set (delete_min (bt_make_tree ln ll lr)))"
    by (rule make_tree.IH(1)[OF left_tree])
  have min_member:
    "key_of (min_node n0 (bt_make_tree ln ll lr)) \<in>
     key_set (bt_make_tree ln ll lr)"
    by (rule min_node_in_tree)
  have min_root: "less (key_of (min_node n0 (bt_make_tree ln ll lr))) (key_of n)"
    using left_order min_member unfolding keys_key_lt_def by blast
  have target:
    "key_set (delete_min (bt_make_tree n (bt_make_tree ln ll lr) r)) =
     key_set (delete_min (bt_make_tree ln ll lr)) \<union>
       Sets_singleton_setoid (key_of n) \<union> key_set r"
    by (simp add: delete_min_make_tree key_set_make_tree)
  show ?case
    unfolding min_node_make_tree target key_keys_lt_def
  proof (intro ballI)
    fix q
    assume member:
      "q \<in> key_set (delete_min (bt_make_tree ln ll lr)) \<union>
       Sets_singleton_setoid (key_of n) \<union> key_set r"
    consider (deleted) "q \<in> key_set (delete_min (bt_make_tree ln ll lr))" |
      (root) "q \<in> Sets_singleton_setoid (key_of n)" |
      (right) "q \<in> key_set r"
      using member by blast
    then show "less (key_of (min_node n0 (bt_make_tree ln ll lr))) q"
    proof cases
      case deleted
      then show ?thesis using ih unfolding key_keys_lt_def by blast
    next
      case root
      have eq: "equivalent q (key_of n)"
        using root unfolding Sets_singleton_setoid_def by simp
      have congr:
        "less (key_of (min_node n0 (bt_make_tree ln ll lr))) q \<longleftrightarrow>
         less (key_of (min_node n0 (bt_make_tree ln ll lr))) (key_of n)"
        using less_proper[of
            "key_of (min_node n0 (bt_make_tree ln ll lr))"
            "key_of (min_node n0 (bt_make_tree ln ll lr))" q "key_of n"]
          equivalent_refl eq by blast
      show ?thesis using congr min_root by blast
    next
      case right
      have root_q: "less (key_of n) q"
        using root_right right unfolding key_keys_lt_def by blast
      show ?thesis using min_root root_q less_trans by blast
    qed
  qed
qed

lemma swap_delete_empty: "swap_delete key bt_empty = bt_empty"
  by (simp add: swap_delete_def t_rect_empty)

lemma swap_delete_make_tree_lt:
  "less key (key_of n) \<Longrightarrow>
   swap_delete key (bt_make_tree n l r) = bt_make_tree n (swap_delete key l) r"
proof -
  assume less: "less key (key_of n)"
  have decision: "dec key (key_of n) = order_lt"
    using compare_spec less by (auto simp: dec_def)
  show ?thesis
    by (simp add: swap_delete_def t_rect_make_tree decision)
qed

lemma swap_delete_make_tree_eq_r_empty:
  "equivalent key (key_of n) \<Longrightarrow>
   swap_delete key (bt_make_tree n l bt_empty) = l"
proof -
  assume equal: "equivalent key (key_of n)"
  have decision: "dec key (key_of n) = order_eq"
    using compare_spec equal by (auto simp: dec_def)
  show ?thesis
    by (simp add: swap_delete_def t_rect_make_tree t_case_empty decision)
qed

lemma swap_delete_make_tree_eq_l_empty:
  "equivalent key (key_of n) \<Longrightarrow>
   swap_delete key (bt_make_tree n bt_empty r) = r"
proof -
  assume equal: "equivalent key (key_of n)"
  have decision: "dec key (key_of n) = order_eq"
    using compare_spec equal by (auto simp: dec_def)
  show ?thesis
    by (cases r rule: t_cases)
      (simp_all add: swap_delete_def t_rect_make_tree
        t_case_empty t_case_make_tree decision)
qed

lemma swap_delete_make_tree_eq:
  "equivalent key (key_of n) \<Longrightarrow>
   swap_delete key
     (bt_make_tree n (bt_make_tree n1 l1 r1) (bt_make_tree n2 l2 r2)) =
   bt_make_tree (min_node n (bt_make_tree n2 l2 r2))
     (bt_make_tree n1 l1 r1) (delete_min (bt_make_tree n2 l2 r2))"
proof -
  assume equal: "equivalent key (key_of n)"
  have decision: "dec key (key_of n) = order_eq"
    using compare_spec equal by (auto simp: dec_def)
  show ?thesis
    by (simp add: swap_delete_def t_rect_make_tree t_case_make_tree decision)
qed

lemma swap_delete_make_tree_gt:
  "less (key_of n) key \<Longrightarrow>
   swap_delete key (bt_make_tree n l r) = bt_make_tree n l (swap_delete key r)"
proof -
  assume greater: "less (key_of n) key"
  have decision: "dec key (key_of n) = order_gt"
    using compare_spec greater by (auto simp: dec_def)
  show ?thesis
    by (simp add: swap_delete_def t_rect_make_tree decision)
qed

lemma delete_min_tree_kv_aux:
  "tree_kv (bt_make_tree n l r) k v \<longleftrightarrow>
   (equivalent k (key_of (min_node n (bt_make_tree n l r))) \<and>
      v = value_of (min_node n (bt_make_tree n l r))) \<or>
   tree_kv (delete_min (bt_make_tree n l r)) k v"
proof (induction l arbitrary: n r rule: t_ind)
  case empty
  show ?case using equivalent_refl
    by (auto simp: delete_min_size_1 min_node_size_1
        tree_kv_make_tree_iff tree_kv_empty_iff)
next
  case (make_tree ln ll lr)
  have same:
    "min_node n (bt_make_tree ln ll lr) = min_node ln (bt_make_tree ln ll lr)"
    by (rule min_node_same_def)
  show ?case using make_tree.IH(1)[of ln lr] same
    by (auto simp: delete_min_make_tree min_node_make_tree tree_kv_make_tree_iff)
qed

lemma delete_min_key_set:
  assumes tree: "SearchTree (bt_make_tree n l r)"
  shows "key_set (delete_min (bt_make_tree n l r)) =
    key_set (bt_make_tree n l r) \<inter>
      - Sets_singleton_setoid
          (key_of (min_node n (bt_make_tree n l r)))"
proof (rule set_eqI)
  fix q
  let ?root = "bt_make_tree n l r"
  let ?minimum = "key_of (min_node n ?root)"
  have min_order: "key_keys_lt ?minimum (key_set (delete_min ?root))"
    by (rule min_node_lt[OF tree])
  show "q \<in> key_set (delete_min ?root) \<longleftrightarrow>
    q \<in> key_set ?root \<inter> - Sets_singleton_setoid ?minimum"
  proof
    assume deleted_member: "q \<in> key_set (delete_min ?root)"
    from key_set_tree_kv[THEN iffD1, OF deleted_member]
    obtain v where deleted_kv: "tree_kv (delete_min ?root) q v" by blast
    have original_kv: "tree_kv ?root q v"
      using delete_min_tree_kv_aux[of n l r q v] deleted_kv by blast
    have original_member: "q \<in> key_set ?root"
      by (rule tree_kv_key_set[OF original_kv])
    have minimum_less: "less ?minimum q"
      using min_order deleted_member unfolding key_keys_lt_def by blast
    have not_equal: "\<not> equivalent q ?minimum"
      using minimum_less less_not_equivalent equivalent_sym by blast
    show "q \<in> key_set ?root \<inter> - Sets_singleton_setoid ?minimum"
      using original_member not_equal
      by (simp add: Sets_singleton_setoid_def)
  next
    assume member:
      "q \<in> key_set ?root \<inter> - Sets_singleton_setoid ?minimum"
    then have original_member: "q \<in> key_set ?root"
      and not_equal: "\<not> equivalent q ?minimum"
      by (auto simp: Sets_singleton_setoid_def)
    from key_set_tree_kv[THEN iffD1, OF original_member]
    obtain v where original_kv: "tree_kv ?root q v" by blast
    from delete_min_tree_kv_aux[of n l r q v, THEN iffD1, OF original_kv]
    show "q \<in> key_set (delete_min ?root)"
      using not_equal by (auto intro: tree_kv_key_set)
  qed
qed

lemma swap_delete_tree_kv_aux:
  assumes tree: "SearchTree tr"
  shows "tree_kv (swap_delete key tr) q v \<longleftrightarrow>
    (\<not> equivalent q key \<and> tree_kv tr q v)"
  using tree
proof (induction tr rule: t_ind)
  case empty
  show ?case by (simp add: swap_delete_empty tree_kv_empty_iff)
next
  case (make_tree n l r)
  from make_tree.prems have left_order: "keys_key_lt (key_set l) (key_of n)"
    and right_order: "key_keys_lt (key_of n) (key_set r)"
    and left_tree: "SearchTree l" and right_tree: "SearchTree r"
    by (simp_all add: SearchTree_make_tree)
  consider (less) "less key (key_of n)" |
    (equal) "equivalent key (key_of n)" |
    (greater) "less (key_of n) key"
    using lt_total[of key "key_of n"] by blast
  then show ?case
  proof cases
    case less
    have root_ne:
      "equivalent q (key_of n) \<Longrightarrow> \<not> equivalent q key"
      using less less_not_equivalent equivalent_sym equivalent_trans by blast
    have right_ne:
      "tree_kv r q v \<Longrightarrow> \<not> equivalent q key"
      using right_order tree_kv_key_set less less_trans less_not_equivalent
        equivalent_sym equivalent_trans
      unfolding key_keys_lt_def by blast
    show ?thesis using less make_tree.IH(1)[OF left_tree] root_ne right_ne
      by (auto simp: swap_delete_make_tree_lt tree_kv_make_tree_iff)
  next
    case greater
    have root_ne:
      "equivalent q (key_of n) \<Longrightarrow> \<not> equivalent q key"
      using greater less_not_equivalent equivalent_sym equivalent_trans by blast
    have left_ne:
      "tree_kv l q v \<Longrightarrow> \<not> equivalent q key"
      using left_order tree_kv_key_set greater less_trans less_not_equivalent
        equivalent_sym equivalent_trans
      unfolding keys_key_lt_def by blast
    show ?thesis using greater make_tree.IH(2)[OF right_tree] root_ne left_ne
      by (auto simp: swap_delete_make_tree_gt tree_kv_make_tree_iff)
  next
    case equal
    have eq_swap: "equivalent q key \<longleftrightarrow> equivalent q (key_of n)"
      using equal equivalent_sym equivalent_trans by blast
    have left_ne: "tree_kv l q v \<Longrightarrow> \<not> equivalent q key"
      using left_order tree_kv_key_set less_not_equivalent eq_swap
      unfolding keys_key_lt_def by blast
    have right_ne: "tree_kv r q v \<Longrightarrow> \<not> equivalent q key"
      using right_order tree_kv_key_set less_not_equivalent equivalent_sym eq_swap
      unfolding key_keys_lt_def by blast
    show ?thesis
    proof (cases l rule: t_cases)
      case empty
      have l_empty: "l = bt_empty" using empty .
      show ?thesis
      proof (cases r rule: t_cases)
        case empty
        show ?thesis using equal eq_swap
          by (simp add: l_empty empty swap_delete_make_tree_eq_r_empty
              tree_kv_empty_iff tree_kv_make_tree_iff)
      next
        case (make_tree rn rl rr)
        have r_shape: "r = bt_make_tree rn rl rr" using make_tree .
        have concrete_right_tree: "SearchTree (bt_make_tree rn rl rr)"
          using right_tree r_shape by simp
        show ?thesis using equal eq_swap right_ne
          by (auto simp: l_empty make_tree swap_delete_make_tree_eq_l_empty
              tree_kv_empty_iff tree_kv_make_tree_iff)
      qed
    next
      case (make_tree ln ll lr)
      have l_shape: "l = bt_make_tree ln ll lr" using make_tree .
      show ?thesis
      proof (cases r rule: t_cases)
        case empty
        show ?thesis using equal eq_swap left_ne
          by (auto simp: empty l_shape swap_delete_make_tree_eq_r_empty
              tree_kv_empty_iff tree_kv_make_tree_iff)
      next
        case (make_tree rn rl rr)
        have same:
          "min_node rn (bt_make_tree rn rl rr) =
           min_node n (bt_make_tree rn rl rr)"
          by (rule min_node_same_def)
        have decomposition:
          "tree_kv (bt_make_tree rn rl rr) q v \<longleftrightarrow>
           (equivalent q
              (key_of (min_node n (bt_make_tree rn rl rr))) \<and>
            v = value_of (min_node n (bt_make_tree rn rl rr))) \<or>
           tree_kv (delete_min (bt_make_tree rn rl rr)) q v"
          using delete_min_tree_kv_aux[of rn rl rr q v] same
          by simp
        show ?thesis using equal eq_swap left_ne right_ne decomposition
          by (auto simp: l_shape make_tree swap_delete_make_tree_eq
              tree_kv_make_tree_iff)
      qed
    qed
  qed
qed

lemma swap_delete_key_set:
  "SearchTree tr \<Longrightarrow>
   key_set (swap_delete key tr) =
     - Sets_singleton_setoid key \<inter> key_set tr"
  by (rule set_eqI)
    (auto simp: key_set_tree_kv swap_delete_tree_kv_aux
      Sets_singleton_setoid_def)

lemma delete_min_Searchtree:
  "SearchTree tr \<Longrightarrow> SearchTree (delete_min tr)"
proof (induction tr rule: t_ind)
  case empty
  show ?case using empty.prems by (simp add: delete_min_empty)
next
  case (make_tree n l r)
  from make_tree.prems have left_order: "keys_key_lt (key_set l) (key_of n)"
    and right_order: "key_keys_lt (key_of n) (key_set r)"
    and left_tree: "SearchTree l" and right_tree: "SearchTree r"
    by (simp_all add: SearchTree_make_tree)
  show ?case
  proof (cases l rule: t_cases)
    case empty
    show ?thesis using right_tree by (simp add: empty delete_min_size_1)
  next
    case (make_tree ln ll lr)
    have l_shape: "l = bt_make_tree ln ll lr" using make_tree .
    have deleted_left_tree: "SearchTree (delete_min l)"
      by (rule make_tree.IH(1)[OF left_tree])
    have concrete_left_tree: "SearchTree (bt_make_tree ln ll lr)"
      using left_tree l_shape by simp
    have concrete_subset:
      "key_set (delete_min (bt_make_tree ln ll lr)) \<subseteq>
       key_set (bt_make_tree ln ll lr)"
      using delete_min_key_set[OF concrete_left_tree] by auto
    have deleted_left_subset: "key_set (delete_min l) \<subseteq> key_set l"
      using concrete_subset l_shape by simp
    have deleted_left_order: "keys_key_lt (key_set (delete_min l)) (key_of n)"
      using left_order deleted_left_subset unfolding keys_key_lt_def by blast
    show ?thesis using deleted_left_order right_order deleted_left_tree right_tree
      by (simp add: l_shape delete_min_make_tree SearchTree_make_tree)
  qed
qed

lemma swap_delete_SearchTree:
  "SearchTree tr \<Longrightarrow> SearchTree (swap_delete key tr)"
proof (induction tr rule: t_ind)
  case empty
  show ?case using empty.prems by (simp add: swap_delete_empty)
next
  case (make_tree n l r)
  from make_tree.prems have left_order: "keys_key_lt (key_set l) (key_of n)"
    and right_order: "key_keys_lt (key_of n) (key_set r)"
    and left_tree: "SearchTree l" and right_tree: "SearchTree r"
    by (simp_all add: SearchTree_make_tree)
  consider (less) "less key (key_of n)" |
    (equal) "equivalent key (key_of n)" |
    (greater) "less (key_of n) key"
    using lt_total[of key "key_of n"] by blast
  then show ?case
  proof cases
    case less
    have changed: "SearchTree (swap_delete key l)"
      by (rule make_tree.IH(1)[OF left_tree])
    have subset: "key_set (swap_delete key l) \<subseteq> key_set l"
      using swap_delete_key_set[OF left_tree, of key] by auto
    have order: "keys_key_lt (key_set (swap_delete key l)) (key_of n)"
      using left_order subset unfolding keys_key_lt_def by blast
    show ?thesis using less order right_order changed right_tree
      by (simp add: swap_delete_make_tree_lt SearchTree_make_tree)
  next
    case greater
    have changed: "SearchTree (swap_delete key r)"
      by (rule make_tree.IH(2)[OF right_tree])
    have subset: "key_set (swap_delete key r) \<subseteq> key_set r"
      using swap_delete_key_set[OF right_tree, of key] by auto
    have order: "key_keys_lt (key_of n) (key_set (swap_delete key r))"
      using right_order subset unfolding key_keys_lt_def by blast
    show ?thesis using greater left_order order left_tree changed
      by (simp add: swap_delete_make_tree_gt SearchTree_make_tree)
  next
    case equal
    show ?thesis
    proof (cases l rule: t_cases)
      case empty
      show ?thesis using equal right_tree
        by (simp add: empty swap_delete_make_tree_eq_l_empty)
    next
      case (make_tree ln ll lr)
      have l_shape: "l = bt_make_tree ln ll lr" using make_tree .
      show ?thesis
      proof (cases r rule: t_cases)
        case empty
        show ?thesis using equal left_tree
          by (simp add: empty swap_delete_make_tree_eq_r_empty)
      next
        case (make_tree rn rl rr)
        have r_shape: "r = bt_make_tree rn rl rr" using make_tree .
        have concrete_right_tree: "SearchTree (bt_make_tree rn rl rr)"
          using right_tree r_shape by simp
        have min_member:
          "key_of (min_node n r) \<in> key_set r"
          using min_node_in_tree[of n rn rl rr] by (simp add: make_tree)
        have root_min: "less (key_of n) (key_of (min_node n r))"
          using right_order min_member unfolding key_keys_lt_def by blast
        have left_min: "keys_key_lt (key_set l) (key_of (min_node n r))"
          using left_order root_min less_trans unfolding keys_key_lt_def by blast
        have min_deleted:
          "key_keys_lt (key_of (min_node n r)) (key_set (delete_min r))"
          using min_node_lt[OF concrete_right_tree, of n] r_shape by simp
        have deleted_right: "SearchTree (delete_min r)"
          by (rule delete_min_Searchtree[OF right_tree])
        show ?thesis
          using equal left_min min_deleted left_tree deleted_right
          by (simp add: l_shape r_shape swap_delete_make_tree_eq
              SearchTree_make_tree)
      qed
    qed
  qed
qed

lemma delete_min_tree_kv:
  "tree_kv (bt_make_tree n l r) k v \<longleftrightarrow>
   (equivalent k (key_of (min_node n (bt_make_tree n l r))) \<and>
      v = value_of (min_node n (bt_make_tree n l r))) \<or>
   tree_kv (delete_min (bt_make_tree n l r)) k v"
  by (rule delete_min_tree_kv_aux)

lemma swap_delete_Abs:
  assumes tree: "SearchTree tr" and abstraction: "Abs tr m"
  shows "Abs (swap_delete key tr) (map.delete key m)"
  unfolding Abs_def
proof (intro allI)
  fix q v
  have old: "m q = Some v \<longleftrightarrow> tree_kv tr q v"
    using abstraction unfolding Abs_def by blast
  show "map.delete key m q = Some v \<longleftrightarrow>
    tree_kv (swap_delete key tr) q v"
    using map.delete_iff old swap_delete_tree_kv_aux[OF tree, of key q v]
    by blast
qed

definition pushdown_left :: "'tree \<Rightarrow> 'tree \<Rightarrow> 'tree" where
  "pushdown_left base_tree tr =
    BIN_TREE_SIG.t_rect bt_empty bt_make_tree t_rec_tree
      base_tree (\<lambda>n _ pushed_l r _. bt_make_tree n pushed_l r) tr"

definition pushdown_delete :: "'key \<Rightarrow> 'tree \<Rightarrow> 'tree" where
  "pushdown_delete key tr =
    BIN_TREE_SIG.t_rect bt_empty bt_make_tree t_rec_tree bt_empty
      (\<lambda>n l pushed_l r pushed_r.
        case dec key (key_of n) of
          order_lt \<Rightarrow> bt_make_tree n pushed_l r
        | order_eq \<Rightarrow> pushdown_left l r
        | order_gt \<Rightarrow> bt_make_tree n l pushed_r) tr"

lemma pushdown_left_empty:
  "pushdown_left base_tree bt_empty = base_tree"
  by (simp add: pushdown_left_def t_rect_empty)

lemma pushdown_delete_empty:
  "pushdown_delete key bt_empty = bt_empty"
  by (simp add: pushdown_delete_def t_rect_empty)

lemma pushdown_left_make_tree:
  "pushdown_left l1 (bt_make_tree n l2 r) =
   bt_make_tree n (pushdown_left l1 l2) r"
  by (simp add: pushdown_left_def t_rect_make_tree)

lemma pushdown_delete_make_tree_lt:
  "less key (key_of n) \<Longrightarrow>
   pushdown_delete key (bt_make_tree n l r) =
     bt_make_tree n (pushdown_delete key l) r"
proof -
  assume less: "less key (key_of n)"
  have "dec key (key_of n) = order_lt"
    using compare_spec less by (auto simp: dec_def)
  then show ?thesis by (simp add: pushdown_delete_def t_rect_make_tree)
qed

lemma pushdown_delete_make_tree_eq:
  "equivalent key (key_of n) \<Longrightarrow>
   pushdown_delete key (bt_make_tree n l r) = pushdown_left l r"
proof -
  assume equal: "equivalent key (key_of n)"
  have "dec key (key_of n) = order_eq"
    using compare_spec equal by (auto simp: dec_def)
  then show ?thesis by (simp add: pushdown_delete_def t_rect_make_tree)
qed

lemma pushdown_delete_make_tree_gt:
  "less (key_of n) key \<Longrightarrow>
   pushdown_delete key (bt_make_tree n l r) =
     bt_make_tree n l (pushdown_delete key r)"
proof -
  assume greater: "less (key_of n) key"
  have "dec key (key_of n) = order_gt"
    using compare_spec greater by (auto simp: dec_def)
  then show ?thesis by (simp add: pushdown_delete_def t_rect_make_tree)
qed

lemma pushdown_left_key_set:
  "key_set (pushdown_left base_tree tr) = key_set base_tree \<union> key_set tr"
proof (induction tr rule: t_ind)
  case empty
  show ?case by (simp add: pushdown_left_empty key_set_empty)
next
  case (make_tree n l r)
  show ?case using make_tree.IH(1)
    by (simp add: pushdown_left_make_tree key_set_make_tree sup_assoc)
qed

lemma pushdown_left_tree_kv_aux:
  "tree_kv (pushdown_left base_tree tr) k v \<longleftrightarrow>
   tree_kv base_tree k v \<or> tree_kv tr k v"
proof (induction tr rule: t_ind)
  case empty
  show ?case by (simp add: pushdown_left_empty tree_kv_empty_iff)
next
  case (make_tree n l r)
  show ?case using make_tree.IH(1)
    by (auto simp: pushdown_left_make_tree tree_kv_make_tree_iff)
qed

lemma pushdown_delete_tree_kv_aux:
  assumes tree: "SearchTree tr"
  shows "tree_kv (pushdown_delete key tr) q v \<longleftrightarrow>
    (\<not> equivalent q key \<and> tree_kv tr q v)"
  using tree
proof (induction tr rule: t_ind)
  case empty
  show ?case by (simp add: pushdown_delete_empty tree_kv_empty_iff)
next
  case (make_tree n l r)
  from make_tree.prems have left_order: "keys_key_lt (key_set l) (key_of n)"
    and right_order: "key_keys_lt (key_of n) (key_set r)"
    and left_tree: "SearchTree l" and right_tree: "SearchTree r"
    by (simp_all add: SearchTree_make_tree)
  consider (less) "less key (key_of n)" |
    (equal) "equivalent key (key_of n)" |
    (greater) "less (key_of n) key"
    using lt_total[of key "key_of n"] by blast
  then show ?case
  proof cases
    case less
    have root_ne:
      "equivalent q (key_of n) \<Longrightarrow> \<not> equivalent q key"
      using less less_not_equivalent equivalent_sym equivalent_trans by blast
    have right_ne: "tree_kv r q v \<Longrightarrow> \<not> equivalent q key"
      using right_order tree_kv_key_set less less_trans less_not_equivalent
        equivalent_sym equivalent_trans
      unfolding key_keys_lt_def by blast
    show ?thesis using less make_tree.IH(1)[OF left_tree] root_ne right_ne
      by (auto simp: pushdown_delete_make_tree_lt tree_kv_make_tree_iff)
  next
    case greater
    have root_ne:
      "equivalent q (key_of n) \<Longrightarrow> \<not> equivalent q key"
      using greater less_not_equivalent equivalent_sym equivalent_trans by blast
    have left_ne: "tree_kv l q v \<Longrightarrow> \<not> equivalent q key"
      using left_order tree_kv_key_set greater less_trans less_not_equivalent
        equivalent_sym equivalent_trans
      unfolding keys_key_lt_def by blast
    show ?thesis using greater make_tree.IH(2)[OF right_tree] root_ne left_ne
      by (auto simp: pushdown_delete_make_tree_gt tree_kv_make_tree_iff)
  next
    case equal
    have eq_swap: "equivalent q key \<longleftrightarrow> equivalent q (key_of n)"
      using equal equivalent_sym equivalent_trans by blast
    have left_ne: "tree_kv l q v \<Longrightarrow> \<not> equivalent q key"
      using left_order tree_kv_key_set less_not_equivalent eq_swap
      unfolding keys_key_lt_def by blast
    have right_ne: "tree_kv r q v \<Longrightarrow> \<not> equivalent q key"
      using right_order tree_kv_key_set less_not_equivalent equivalent_sym eq_swap
      unfolding key_keys_lt_def by blast
    show ?thesis using equal eq_swap left_ne right_ne pushdown_left_tree_kv_aux
      by (auto simp: pushdown_delete_make_tree_eq tree_kv_make_tree_iff)
  qed
qed

lemma pushdown_delete_key_set:
  "SearchTree tr \<Longrightarrow>
   key_set (pushdown_delete key tr) =
     - Sets_singleton_setoid key \<inter> key_set tr"
  by (rule set_eqI)
    (auto simp: key_set_tree_kv pushdown_delete_tree_kv_aux
      Sets_singleton_setoid_def)

lemma pushdown_left_SearchTree:
  assumes left_tree: "SearchTree base_tree" and right_tree: "SearchTree tr"
    and ordered: "keys_keys_lt (key_set base_tree) (key_set tr)"
  shows "SearchTree (pushdown_left base_tree tr)"
  using right_tree ordered
proof (induction tr rule: t_ind)
  case empty
  show ?case using left_tree by (simp add: pushdown_left_empty)
next
  case (make_tree n l r)
  from make_tree.prems(1) have l_order: "keys_key_lt (key_set l) (key_of n)"
    and r_order: "key_keys_lt (key_of n) (key_set r)"
    and l_tree: "SearchTree l" and r_tree: "SearchTree r"
    by (simp_all add: SearchTree_make_tree)
  have tl_l: "keys_keys_lt (key_set base_tree) (key_set l)"
    using make_tree.prems(2) by (auto simp: keys_keys_lt_def key_set_make_tree)
  have tl_root: "keys_key_lt (key_set base_tree) (key_of n)"
    using make_tree.prems(2) equivalent_refl
    by (auto simp: keys_keys_lt_def key_set_make_tree keys_key_lt_def
        Sets_singleton_setoid_def)
  have pushed_left_tree: "SearchTree (pushdown_left base_tree l)"
    by (rule make_tree.IH(1)[OF l_tree tl_l])
  have pushed_order: "keys_key_lt (key_set (pushdown_left base_tree l)) (key_of n)"
  proof -
    have keys:
      "key_set (pushdown_left base_tree l) = key_set base_tree \<union> key_set l"
      by (rule pushdown_left_key_set)
    show ?thesis using tl_root l_order keys
      unfolding keys_key_lt_def by blast
  qed
  show ?case using pushed_order r_order pushed_left_tree r_tree
    by (simp add: pushdown_left_make_tree SearchTree_make_tree)
qed

lemma pushdown_delete_SearchTree:
  "SearchTree tr \<Longrightarrow> SearchTree (pushdown_delete key tr)"
proof (induction tr rule: t_ind)
  case empty
  show ?case using empty.prems by (simp add: pushdown_delete_empty)
next
  case (make_tree n l r)
  from make_tree.prems have left_order: "keys_key_lt (key_set l) (key_of n)"
    and right_order: "key_keys_lt (key_of n) (key_set r)"
    and left_tree: "SearchTree l" and right_tree: "SearchTree r"
    by (simp_all add: SearchTree_make_tree)
  consider (less) "less key (key_of n)" |
    (equal) "equivalent key (key_of n)" |
    (greater) "less (key_of n) key"
    using lt_total[of key "key_of n"] by blast
  then show ?case
  proof cases
    case less
    have changed: "SearchTree (pushdown_delete key l)"
      by (rule make_tree.IH(1)[OF left_tree])
    have subset: "key_set (pushdown_delete key l) \<subseteq> key_set l"
      using pushdown_delete_key_set[OF left_tree, of key] by auto
    have order: "keys_key_lt (key_set (pushdown_delete key l)) (key_of n)"
      using left_order subset unfolding keys_key_lt_def by blast
    show ?thesis using less order right_order changed right_tree
      by (simp add: pushdown_delete_make_tree_lt SearchTree_make_tree)
  next
    case equal
    have across: "keys_keys_lt (key_set l) (key_set r)"
      by (rule keys_key_keys_lt_trans[OF left_order right_order])
    show ?thesis using equal
      by (simp add: pushdown_delete_make_tree_eq
          pushdown_left_SearchTree[OF left_tree right_tree across])
  next
    case greater
    have changed: "SearchTree (pushdown_delete key r)"
      by (rule make_tree.IH(2)[OF right_tree])
    have subset: "key_set (pushdown_delete key r) \<subseteq> key_set r"
      using pushdown_delete_key_set[OF right_tree, of key] by auto
    have order: "key_keys_lt (key_of n) (key_set (pushdown_delete key r))"
      using right_order subset unfolding key_keys_lt_def by blast
    show ?thesis using greater left_order order left_tree changed
      by (simp add: pushdown_delete_make_tree_gt SearchTree_make_tree)
  qed
qed

lemma pushdown_left_tree_kv:
  "tree_kv (pushdown_left base_tree tr) k v \<longleftrightarrow>
   tree_kv base_tree k v \<or> tree_kv tr k v"
  by (rule pushdown_left_tree_kv_aux)

lemma pushdown_delete_Abs:
  assumes tree: "SearchTree tr" and abstraction: "Abs tr m"
  shows "Abs (pushdown_delete key tr) (map.delete key m)"
  unfolding Abs_def
proof (intro allI)
  fix q v
  have old: "m q = Some v \<longleftrightarrow> tree_kv tr q v"
    using abstraction unfolding Abs_def by blast
  show "map.delete key m q = Some v \<longleftrightarrow>
    tree_kv (pushdown_delete key tr) q v"
    using map.delete_iff old pushdown_delete_tree_kv_aux[OF tree, of key q v]
    by blast
qed

end

unbundle no proper_relation_syntax

end
