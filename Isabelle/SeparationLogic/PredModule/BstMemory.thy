theory BstMemory
  imports BstPure BstNodeStore SllPred
begin

locale BstPredWithStoreSig = BstNodeStoreSig + BstPureSig
begin

lemma bst_sep_comm: "P \<star>\<^sub>p Q = Q \<star>\<^sub>p P"
  using logic_equiv_sepcon_comm unfolding logic_equiv_def derivable1_def by blast

lemma bst_sep_assoc: "(P \<star>\<^sub>p Q) \<star>\<^sub>p R = P \<star>\<^sub>p (Q \<star>\<^sub>p R)"
  using logic_equiv_sepcon_assoc unfolding logic_equiv_def derivable1_def by blast

lemma bst_sep_left_comm: "P \<star>\<^sub>p (Q \<star>\<^sub>p R) = Q \<star>\<^sub>p (P \<star>\<^sub>p R)"
  by (simp only: bst_sep_assoc[symmetric]; subst bst_sep_comm[of P Q]; rule refl)

lemma bst_exp_frame: "exp F \<star>\<^sub>p Q = exp (\<lambda>x. F x \<star>\<^sub>p Q)"
  by (auto simp: exp_def sepcon_def)

lemma bst_pure_frame: "(\<lceil>b\<rceil>\<^sub>p && P) \<star>\<^sub>p Q = \<lceil>b\<rceil>\<^sub>p && (P \<star>\<^sub>p Q)"
  by (auto simp: coq_prop_def andp_def sepcon_def)

lemma bst_exp_mono:
  "(\<And>x. P x |-- Q x) \<Longrightarrow> exp P |-- exp Q"
  by (auto simp: derivable1_def exp_def)

lemma bst_pure_mono:
  "P |-- Q \<Longrightarrow> \<lceil>b\<rceil>\<^sub>p && P |-- \<lceil>b\<rceil>\<^sub>p && Q"
  by (auto simp: derivable1_def andp_def)

lemma bst_exp_elim:
  "(\<And>x. P x |-- Q) \<Longrightarrow> exp P |-- Q"
  by (auto simp: derivable1_def exp_def)

lemma bst_pure_elim:
  "(b \<Longrightarrow> P |-- Q) \<Longrightarrow> \<lceil>b\<rceil>\<^sub>p && P |-- Q"
  by (auto simp: derivable1_def andp_def coq_prop_def)

lemma bst_frame_exp: "P \<star>\<^sub>p exp F = exp (\<lambda>x. P \<star>\<^sub>p F x)"
  by (auto simp: exp_def sepcon_def)

lemma bst_frame_pure: "P \<star>\<^sub>p (\<lceil>b\<rceil>\<^sub>p && Q) = \<lceil>b\<rceil>\<^sub>p && (P \<star>\<^sub>p Q)"
  by (auto simp: coq_prop_def andp_def sepcon_def)

lemma bst_attach_slot_left:
  "((((((F \<star>\<^sub>p K) \<star>\<^sub>p V) \<star>\<^sub>p R) \<star>\<^sub>p B) \<star>\<^sub>p X) \<star>\<^sub>p H) \<star>\<^sub>p T =
    (X \<star>\<^sub>p F) \<star>\<^sub>p (((((K \<star>\<^sub>p V) \<star>\<^sub>p H) \<star>\<^sub>p R) \<star>\<^sub>p T) \<star>\<^sub>p B)"
  by (simp add: bst_sep_assoc bst_sep_comm bst_sep_left_comm)

lemma bst_attach_slot_right:
  "((((((F \<star>\<^sub>p K) \<star>\<^sub>p V) \<star>\<^sub>p L) \<star>\<^sub>p B) \<star>\<^sub>p X) \<star>\<^sub>p H) \<star>\<^sub>p T =
    (X \<star>\<^sub>p F) \<star>\<^sub>p (((((K \<star>\<^sub>p V) \<star>\<^sub>p L) \<star>\<^sub>p H) \<star>\<^sub>p B) \<star>\<^sub>p T)"
  by (simp add: bst_sep_assoc bst_sep_comm bst_sep_left_comm)

fun store_tree :: "addr \<Rightarrow> ('key, 'value) bst_tree \<Rightarrow> 'm Model_L" where
  "store_tree p Leaf = \<lceil>p = 0\<rceil>\<^sub>p && emp"
| "store_tree p (Node l (k,v) r) = \<lceil>p \<noteq> 0\<rceil>\<^sub>p &&
    (\<lceil>valid_key k\<rceil>\<^sub>p && exp (\<lambda>pl. exp (\<lambda>pr.
      (((((store_key p k \<star>\<^sub>p store_value p v) \<star>\<^sub>p store_left p pl)
        \<star>\<^sub>p store_right p pr) \<star>\<^sub>p store_tree pl l) \<star>\<^sub>p store_tree pr r))))"

fun store_pt :: "addr \<Rightarrow> addr \<Rightarrow> ('key, 'value) partial_tree \<Rightarrow> 'm Model_L" where
  "store_pt p root [] = \<lceil>p = root\<rceil>\<^sub>p && emp"
| "store_pt p root (LH k v tr # pt) = exp (\<lambda>fa. exp (\<lambda>bro.
    \<lceil>fa \<noteq> 0\<rceil>\<^sub>p && (\<lceil>valid_key k\<rceil>\<^sub>p &&
      (((((store_left fa p \<star>\<^sub>p store_key fa k) \<star>\<^sub>p store_value fa v)
        \<star>\<^sub>p store_right fa bro) \<star>\<^sub>p store_tree bro tr) \<star>\<^sub>p store_pt fa root pt))))"
| "store_pt p root (RH k v tr # pt) = exp (\<lambda>fa. exp (\<lambda>bro.
    \<lceil>fa \<noteq> 0\<rceil>\<^sub>p && (\<lceil>valid_key k\<rceil>\<^sub>p &&
      (((((store_right fa p \<star>\<^sub>p store_key fa k) \<star>\<^sub>p store_value fa v)
        \<star>\<^sub>p store_left fa bro) \<star>\<^sub>p store_tree bro tr) \<star>\<^sub>p store_pt fa root pt))))"

fun store_ptb :: "addr \<Rightarrow> addr \<Rightarrow> ('key, 'value) partial_tree \<Rightarrow> 'm Model_L" where
  "store_ptb p2 root [] = \<lceil>p2 = root\<rceil>\<^sub>p && emp"
| "store_ptb p2 root (LH k v tr # pt) = exp (\<lambda>fa. exp (\<lambda>p2_fa. exp (\<lambda>bro.
    \<lceil>fa \<noteq> 0\<rceil>\<^sub>p && (\<lceil>valid_key k\<rceil>\<^sub>p &&
      (\<lceil>left_addr fa = p2\<rceil>\<^sub>p &&
      (((((store_ptr p2_fa fa \<star>\<^sub>p store_key fa k) \<star>\<^sub>p store_value fa v)
        \<star>\<^sub>p store_right fa bro) \<star>\<^sub>p store_tree bro tr) \<star>\<^sub>p store_ptb p2_fa root pt))))))"
| "store_ptb p2 root (RH k v tr # pt) = exp (\<lambda>fa. exp (\<lambda>p2_fa. exp (\<lambda>bro.
    \<lceil>fa \<noteq> 0\<rceil>\<^sub>p && (\<lceil>valid_key k\<rceil>\<^sub>p &&
      (\<lceil>right_addr fa = p2\<rceil>\<^sub>p &&
      (((((store_ptr p2_fa fa \<star>\<^sub>p store_key fa k) \<star>\<^sub>p store_value fa v)
        \<star>\<^sub>p store_left fa bro) \<star>\<^sub>p store_tree bro tr) \<star>\<^sub>p store_ptb p2_fa root pt))))))"

definition store_map :: "addr \<Rightarrow> ('key, 'value) bst_mapping \<Rightarrow> 'm Model_L" where
  "store_map p m = exp (\<lambda>tr. \<lceil>SearchTree tr\<rceil>\<^sub>p &&
    (\<lceil>Abs tr m\<rceil>\<^sub>p && store_tree p tr))"

lemma store_tree_zero:
  "p = 0 \<Longrightarrow> store_tree p tr |-- \<lceil>tr = Leaf\<rceil>\<^sub>p && emp"
  by (cases tr; auto simp: derivable1_def andp_def coq_prop_def split: prod.splits)

lemma store_tree_not_zero:
  "p \<noteq> 0 \<Longrightarrow> store_tree p tr |--
    exp (\<lambda>l. exp (\<lambda>k. exp (\<lambda>v. exp (\<lambda>r. exp (\<lambda>pl. exp (\<lambda>pr.
      \<lceil>tr = Node l (k,v) r\<rceil>\<^sub>p && (\<lceil>valid_key k\<rceil>\<^sub>p &&
      (\<lceil>p \<noteq> 0\<rceil>\<^sub>p && (\<lceil>valid_key k\<rceil>\<^sub>p &&
        (((((store_key p k \<star>\<^sub>p store_value p v) \<star>\<^sub>p store_left p pl)
          \<star>\<^sub>p store_right p pr) \<star>\<^sub>p store_tree pl l) \<star>\<^sub>p store_tree pr r))))))))))"
  by (cases tr; auto simp: derivable1_def andp_def coq_prop_def exp_def split: prod.splits)

lemma store_tree_make_tree:
  "p \<noteq> 0 \<Longrightarrow> valid_key k \<Longrightarrow>
    (((((store_key p k \<star>\<^sub>p store_value p v) \<star>\<^sub>p store_left p pl)
      \<star>\<^sub>p store_right p pr) \<star>\<^sub>p store_tree pl l) \<star>\<^sub>p store_tree pr r)
      |-- store_tree p (Node l (k,v) r)"
  by (auto simp: derivable1_def andp_def coq_prop_def exp_def)

lemma store_tree_size_1:
  "p \<noteq> 0 \<Longrightarrow> valid_key k \<Longrightarrow>
    ((store_key p k \<star>\<^sub>p store_value p v) \<star>\<^sub>p store_left p 0)
      \<star>\<^sub>p store_right p 0 |-- store_tree p (Node Leaf (k,v) Leaf)"
  using store_tree_make_tree[of p k v 0 0 Leaf Leaf]
  by (simp add: andp_def coq_prop_def storeaux_sep_emp)

lemma store_ptb_LH:
  "fa \<noteq> 0 \<Longrightarrow> valid_key k \<Longrightarrow>
    (((store_ptr p2_fa fa \<star>\<^sub>p store_key fa k) \<star>\<^sub>p store_value fa v)
      \<star>\<^sub>p store_right fa bro) \<star>\<^sub>p store_tree bro tr
    |-- store_ptb (left_addr fa) p2_fa [LH k v tr]"
  by (auto simp: derivable1_def andp_def coq_prop_def exp_def storeaux_sep_emp)

lemma store_ptb_RH:
  "fa \<noteq> 0 \<Longrightarrow> valid_key k \<Longrightarrow>
    (((store_ptr p2_fa fa \<star>\<^sub>p store_key fa k) \<star>\<^sub>p store_value fa v)
      \<star>\<^sub>p store_left fa bro) \<star>\<^sub>p store_tree bro tr
    |-- store_ptb (right_addr fa) p2_fa [RH k v tr]"
  by (auto simp: derivable1_def andp_def coq_prop_def exp_def storeaux_sep_emp)

lemma store_pt_LH:
  "fa \<noteq> 0 \<Longrightarrow> valid_key k \<Longrightarrow>
    (((store_key fa k \<star>\<^sub>p store_value fa v) \<star>\<^sub>p store_left fa p)
      \<star>\<^sub>p store_right fa bro) \<star>\<^sub>p store_tree bro tr
    |-- store_pt p fa [LH k v tr]"
proof -
  assume nz: "fa \<noteq> 0" and valid: "valid_key k"
  have permutation:
    "(((store_key fa k \<star>\<^sub>p store_value fa v) \<star>\<^sub>p store_left fa p)
      \<star>\<^sub>p store_right fa bro) \<star>\<^sub>p store_tree bro tr =
     (((store_left fa p \<star>\<^sub>p store_key fa k) \<star>\<^sub>p store_value fa v)
      \<star>\<^sub>p store_right fa bro) \<star>\<^sub>p store_tree bro tr"
    by (simp add: bst_sep_assoc bst_sep_comm bst_sep_left_comm)
  show ?thesis unfolding permutation
    using nz valid by (auto simp: derivable1_def andp_def coq_prop_def exp_def storeaux_sep_emp)
qed

lemma store_pt_RH:
  "fa \<noteq> 0 \<Longrightarrow> valid_key k \<Longrightarrow>
    (((store_key fa k \<star>\<^sub>p store_value fa v) \<star>\<^sub>p store_right fa p)
      \<star>\<^sub>p store_left fa bro) \<star>\<^sub>p store_tree bro tr
    |-- store_pt p fa [RH k v tr]"
proof -
  assume nz: "fa \<noteq> 0" and valid: "valid_key k"
  have permutation:
    "(((store_key fa k \<star>\<^sub>p store_value fa v) \<star>\<^sub>p store_right fa p)
      \<star>\<^sub>p store_left fa bro) \<star>\<^sub>p store_tree bro tr =
     (((store_right fa p \<star>\<^sub>p store_key fa k) \<star>\<^sub>p store_value fa v)
      \<star>\<^sub>p store_left fa bro) \<star>\<^sub>p store_tree bro tr"
    by (simp add: bst_sep_assoc bst_sep_comm bst_sep_left_comm)
  show ?thesis unfolding permutation
    using nz valid by (auto simp: derivable1_def andp_def coq_prop_def exp_def storeaux_sep_emp)
qed

lemma store_pt_app:
  "store_pt p mid pt1 \<star>\<^sub>p store_pt mid root pt2 |-- store_pt p root (pt1 @ pt2)"
proof (induction pt1 arbitrary: p)
  case Nil
  then show ?case using unit_spec join_comm
    by (auto simp: derivable1_def andp_def coq_prop_def sepcon_def emp_def; blast)
next
  case (Cons h pt1)
  show ?case
    by (cases h; simp only: store_pt.simps append_Cons bst_exp_frame bst_pure_frame bst_sep_assoc;
      rule bst_exp_mono; rule bst_exp_mono; rule bst_pure_mono; rule bst_pure_mono;
      (rule derivable1_sepcon_mono[OF derivable1_refl])+; rule Cons.IH)
qed

lemma store_ptb_app:
  "store_ptb p2 mid pt1 \<star>\<^sub>p store_ptb mid root pt2 |-- store_ptb p2 root (pt1 @ pt2)"
proof (induction pt1 arbitrary: p2)
  case Nil
  then show ?case using unit_spec join_comm
    by (auto simp: derivable1_def andp_def coq_prop_def sepcon_def emp_def; blast)
next
  case (Cons h pt1)
  show ?case
    by (cases h; simp only: store_ptb.simps append_Cons bst_exp_frame bst_pure_frame bst_sep_assoc;
      rule bst_exp_mono; rule bst_exp_mono; rule bst_exp_mono;
      rule bst_pure_mono; rule bst_pure_mono; rule bst_pure_mono;
      (rule derivable1_sepcon_mono[OF derivable1_refl])+; rule Cons.IH)
qed

lemma store_combine:
  "store_tree p tr \<star>\<^sub>p store_pt p root pt |-- store_tree root (combine_tree pt tr)"
proof (induction pt arbitrary: p tr)
  case Nil
  then show ?case using unit_spec
    by (auto simp: derivable1_def andp_def coq_prop_def sepcon_def emp_def; blast)
next
  case (Cons h pt)
  show ?case
  proof (cases h)
    case (LH k v broTree)
    show ?thesis
      unfolding LH store_pt.simps combine_tree.simps
      unfolding bst_frame_exp bst_frame_pure
    proof (rule bst_exp_elim, rule bst_exp_elim, rule bst_pure_elim, rule bst_pure_elim)
      fix fa bro
      assume nz: "fa \<noteq> 0" and valid: "valid_key k"
      have permutation:
        "store_tree p tr \<star>\<^sub>p
          (((((store_left fa p \<star>\<^sub>p store_key fa k) \<star>\<^sub>p store_value fa v)
            \<star>\<^sub>p store_right fa bro) \<star>\<^sub>p store_tree bro broTree) \<star>\<^sub>p store_pt fa root pt) =
        (((((store_key fa k \<star>\<^sub>p store_value fa v) \<star>\<^sub>p store_left fa p)
          \<star>\<^sub>p store_right fa bro) \<star>\<^sub>p store_tree p tr) \<star>\<^sub>p store_tree bro broTree)
          \<star>\<^sub>p store_pt fa root pt"
        by (simp add: bst_sep_assoc bst_sep_comm bst_sep_left_comm)
      show "store_tree p tr \<star>\<^sub>p
          (((((store_left fa p \<star>\<^sub>p store_key fa k) \<star>\<^sub>p store_value fa v)
            \<star>\<^sub>p store_right fa bro) \<star>\<^sub>p store_tree bro broTree) \<star>\<^sub>p store_pt fa root pt)
        |-- store_tree root (combine_tree pt (Node tr (k,v) broTree))"
        unfolding permutation
        by (rule derivable1_trans[OF derivable1_sepcon_mono[OF store_tree_make_tree[OF nz valid] derivable1_refl] Cons.IH])
    qed
  next
    case (RH k v broTree)
    show ?thesis
      unfolding RH store_pt.simps combine_tree.simps
      unfolding bst_frame_exp bst_frame_pure
    proof (rule bst_exp_elim, rule bst_exp_elim, rule bst_pure_elim, rule bst_pure_elim)
      fix fa bro
      assume nz: "fa \<noteq> 0" and valid: "valid_key k"
      have permutation:
        "store_tree p tr \<star>\<^sub>p
          (((((store_right fa p \<star>\<^sub>p store_key fa k) \<star>\<^sub>p store_value fa v)
            \<star>\<^sub>p store_left fa bro) \<star>\<^sub>p store_tree bro broTree) \<star>\<^sub>p store_pt fa root pt) =
        (((((store_key fa k \<star>\<^sub>p store_value fa v) \<star>\<^sub>p store_left fa bro)
          \<star>\<^sub>p store_right fa p) \<star>\<^sub>p store_tree bro broTree) \<star>\<^sub>p store_tree p tr)
          \<star>\<^sub>p store_pt fa root pt"
        by (simp add: bst_sep_assoc bst_sep_comm bst_sep_left_comm)
      show "store_tree p tr \<star>\<^sub>p
          (((((store_right fa p \<star>\<^sub>p store_key fa k) \<star>\<^sub>p store_value fa v)
            \<star>\<^sub>p store_left fa bro) \<star>\<^sub>p store_tree bro broTree) \<star>\<^sub>p store_pt fa root pt)
        |-- store_tree root (combine_tree pt (Node broTree (k,v) tr))"
        unfolding permutation
        by (rule derivable1_trans[OF derivable1_sepcon_mono[OF store_tree_make_tree[OF nz valid] derivable1_refl] Cons.IH])
    qed
  qed
qed

lemma store_ptb_store_tree:
  "(store_ptb p2 root pt \<star>\<^sub>p store_ptr p2 p) \<star>\<^sub>p store_tree p tr |--
    exp (\<lambda>p_root. store_ptr root p_root \<star>\<^sub>p store_tree p_root (combine_tree pt tr))"
proof (induction pt arbitrary: p2 p tr)
  case Nil
  then show ?case using unit_spec join_comm
    by (auto simp: derivable1_def andp_def coq_prop_def sepcon_def emp_def exp_def; blast)
next
  case (Cons h pt)
  show ?case
  proof (cases h)
    case (LH k v broTree)
    show ?thesis
      unfolding LH store_ptb.simps combine_tree.simps bst_exp_frame bst_pure_frame
    proof (rule bst_exp_elim, rule bst_exp_elim, rule bst_exp_elim,
        rule bst_pure_elim, rule bst_pure_elim, rule bst_pure_elim)
      fix fa p2_fa bro
      assume nz: "fa \<noteq> 0" and valid: "valid_key k" and slot: "left_addr fa = p2"
      have link: "store_ptr p2 p = store_left fa p" using slot by (simp add: store_left_eq)
      show "((((((store_ptr p2_fa fa \<star>\<^sub>p store_key fa k) \<star>\<^sub>p store_value fa v)
          \<star>\<^sub>p store_right fa bro) \<star>\<^sub>p store_tree bro broTree)
          \<star>\<^sub>p store_ptb p2_fa root pt) \<star>\<^sub>p store_ptr p2 p) \<star>\<^sub>p store_tree p tr |--
        exp (\<lambda>p_root. store_ptr root p_root \<star>\<^sub>p store_tree p_root (combine_tree pt (Node tr (k,v) broTree)))"
        unfolding link bst_attach_slot_left
        by (rule derivable1_trans[OF derivable1_sepcon_mono[OF derivable1_refl store_tree_make_tree[OF nz valid]] Cons.IH])
    qed
  next
    case (RH k v broTree)
    show ?thesis
      unfolding RH store_ptb.simps combine_tree.simps bst_exp_frame bst_pure_frame
    proof (rule bst_exp_elim, rule bst_exp_elim, rule bst_exp_elim,
        rule bst_pure_elim, rule bst_pure_elim, rule bst_pure_elim)
      fix fa p2_fa bro
      assume nz: "fa \<noteq> 0" and valid: "valid_key k" and slot: "right_addr fa = p2"
      have link: "store_ptr p2 p = store_right fa p" using slot by (simp add: store_right_eq)
      show "((((((store_ptr p2_fa fa \<star>\<^sub>p store_key fa k) \<star>\<^sub>p store_value fa v)
          \<star>\<^sub>p store_left fa bro) \<star>\<^sub>p store_tree bro broTree)
          \<star>\<^sub>p store_ptb p2_fa root pt) \<star>\<^sub>p store_ptr p2 p) \<star>\<^sub>p store_tree p tr |--
        exp (\<lambda>p_root. store_ptr root p_root \<star>\<^sub>p store_tree p_root (combine_tree pt (Node broTree (k,v) tr)))"
        unfolding link bst_attach_slot_right
        by (rule derivable1_trans[OF derivable1_sepcon_mono[OF derivable1_refl store_tree_make_tree[OF nz valid]] Cons.IH])
    qed
  qed
qed

end

end
