theory dijkstra
  imports floyd Graph_Nonnegative_Weights
begin

context Destruct1nPath
begin
context
  fixes g :: 'g and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option"
  assumes NN: "EdgeWeight.nonnegative_edges weight g"
begin
interpretation W: EdgeWeight weight .
interpretation M: WeightedEPath_Operations pg pd weight .

lemma non_neg_epath:
  assumes P: "valid_epath g u p v"
  shows "Z_op_le (Some 0) (W.epath_weight g p)"
proof -
  have ALL: "\<And>p. Z_op_le (Some 0) (W.epath_weight g p)"
  proof -
    fix p show "Z_op_le (Some 0) (W.epath_weight g p)"
    proof (induction p)
      case Nil then show ?case by (simp add: W.epath_weight_nil Z_op_le_refl)
    next
      case (Cons e p)
      have E: "Z_op_le (Some 0) (weight g e)" using NN unfolding W.nonnegative_edges_def by blast
      show ?case using Z_op_plus_mono[OF E Cons.IH]
        by (simp add: W.epath_weight_cons Z_op_plus_O_l)
    qed
  qed
  show ?thesis by (rule ALL)
qed

lemma non_neg_loop:
  "valid_epath g u p u \<Longrightarrow> Z_op_le (Some 0) (W.epath_weight g p)"
  by (rule non_neg_epath)

lemma valid_epath_non_neg:
  "valid_epath g u p v \<Longrightarrow> Z_op_le (Some 0) (W.epath_weight g p)"
  by (rule non_neg_epath)

lemma min_value_weight_epath_refl: "M.min_value_weight_epath g v v (Some 0)"
  unfolding M.min_value_weight_epath_def isabelle_Z_min_default_iff
proof (rule conjI)
  show "\<forall>p. valid_epath g v p v \<longrightarrow> Z_op_le (Some 0) (W.epath_weight g p)"
  proof (intro allI impI)
    fix p assume P: "valid_epath g v p v"
    show "Z_op_le (Some 0) (W.epath_weight g p)" by (rule non_neg_epath[OF P])
  qed
next
  show "Some 0 = None \<or> (\<exists>p. valid_epath g v p v \<and> W.epath_weight g p = Some 0)"
    by (intro disjI2 exI[where x="[]"] conjI) (rule valid_epath_empty, simp add: W.epath_weight_nil)
qed

lemma min_value_weight_epath_in_vset_refl: "M.min_value_weight_epath_in_vset g v v S (Some 0)"
  unfolding M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff
proof (rule conjI)
  show "\<forall>p. is_epath_through_vset g v p v S \<longrightarrow> Z_op_le (Some 0) (W.epath_weight g p)"
  proof (intro allI impI)
    fix p assume P: "is_epath_through_vset g v p v S"
    have V: "valid_epath g v p v" using P unfolding is_epath_through_vset_def by blast
    show "Z_op_le (Some 0) (W.epath_weight g p)" by (rule non_neg_epath[OF V])
  qed
next
  show "Some 0 = None \<or> (\<exists>p. is_epath_through_vset g v p v S \<and> W.epath_weight g p = Some 0)"
    by (intro disjI2 exI[where x="[]"] conjI)
      (rule is_epath_through_vset_nil, simp add: W.epath_weight_nil)
qed

theorem min_value_weight_epath_in_vset_exist:
  "\<exists>z. M.min_value_weight_epath_in_vset g u v S z"
  unfolding M.min_value_weight_epath_in_vset_def
proof (rule isabelle_Z_min_default_exists)
  fix p assume P: "is_epath_through_vset g u p v S"
  have V: "valid_epath g u p v" using P unfolding is_epath_through_vset_def by blast
  show "Z_op_le (Some 0) (W.epath_weight g p)" by (rule non_neg_epath[OF V])
qed

theorem min_value_weight_epath_exist: "\<exists>z. M.min_value_weight_epath g u v z"
  unfolding M.min_value_weight_epath_def
proof (rule isabelle_Z_min_default_exists)
  fix p assume P: "valid_epath g u p v"
  show "Z_op_le (Some 0) (W.epath_weight g p)" by (rule non_neg_epath[OF P])
qed

context
  fixes gvalid :: "'g \<Rightarrow> bool" and src :: 'v
  assumes UD: "StepUniqueDirected pg gvalid" and G: "gvalid g"
begin

theorem dijkstra_greedy_choice_correct:
  assumes TENT: "\<And>v. \<not> S v \<Longrightarrow> M.min_value_weight_epath_in_vset g src v S (dist v)"
    and MIN: "min_object_of_subset Z_op_le (\<lambda>v. \<not> S v) dist u"
  shows "M.min_value_weight_epath g src u (dist u)"
proof -
  have NU: "\<not> S u" and ORDER: "\<And>x. \<not> S x \<Longrightarrow> Z_op_le (dist u) (dist x)"
    using MIN unfolding MaxMin.min_object_of_subset_def by blast+
  have LOWER: "\<forall>p. valid_epath g src p u \<longrightarrow> Z_op_le (dist u) (W.epath_weight g p)"
  proof (intro allI impI)
    fix p assume P: "valid_epath g src p u"
    obtain x a b where A: "is_epath_through_vset g src a x S" and NX: "\<not> S x"
      and B: "valid_epath g x b u" and EQ: "p = a @ b"
      using is_epath_through_vset_greedy_cut[where S=S, OF UD G P NU] by blast
    have MX: "M.min_value_weight_epath_in_vset g src x S (dist x)" by (rule TENT[OF NX])
    have XA: "Z_op_le (dist x) (W.epath_weight g a)"
      using MX A unfolding M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff by blast
    have NB: "Z_op_le (Some 0) (W.epath_weight g b)" by (rule non_neg_epath[OF B])
    have AP: "Z_op_le (W.epath_weight g a) (W.epath_weight g p)"
      using Z_op_plus_mono[OF Z_op_le_refl NB] by (simp add: EQ W.epath_weight_app_assoc Z_op_plus_O_r)
    show "Z_op_le (dist u) (W.epath_weight g p)" by (rule Z_op_le_trans[OF ORDER[OF NX] Z_op_le_trans[OF XA AP]])
  qed
  have WIT: "dist u = None \<or> (\<exists>p. valid_epath g src p u \<and> W.epath_weight g p = dist u)"
    using TENT[OF NU] unfolding M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff
      is_epath_through_vset_def by blast
  show ?thesis using LOWER WIT by (simp only: M.min_value_weight_epath_def isabelle_Z_min_default_iff)
qed
end
end
end

context PathComposition
begin
context
  fixes g :: 'g and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option" and src :: 'v
begin
interpretation W: EdgeWeight weight .
interpretation M: WeightedEPath_Operations pg pd weight .

theorem dijkstra_visited_keep:
  assumes V: "M.min_value_weight_epath g src v (dist v)"
    and U: "M.min_value_weight_epath_in_vset g src u S (dist u)"
    and E: "step_aux g e u v"
  shows "Z_op_le (dist v) (Z_op_plus (dist u) (weight g e))"
proof (cases "dist u = None")
  case True then show ?thesis by (simp add: Z_op_plus_def Z_op_le_none_r)
next
  case False
  obtain p where P: "is_epath_through_vset g src p u S" and EQ: "W.epath_weight g p = dist u"
    using U False unfolding M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff by blast
  have VP: "valid_epath g src p u" using P unfolding is_epath_through_vset_def by blast
  have APP: "valid_epath g src (p @ [e]) v" by (rule valid_epath_snoc[OF VP E])
  have LOWER: "Z_op_le (dist v) (W.epath_weight g (p @ [e]))"
    using V APP unfolding M.min_value_weight_epath_def isabelle_Z_min_default_iff by blast
  show ?thesis using LOWER EQ by (simp add: W.epath_weight_app_assoc W.epath_weight_single)
qed
end
end

context Destruct1nPath
begin
context
  fixes g :: 'g and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option" and src :: 'v
    and gvalid :: "'g \<Rightarrow> bool"
  assumes NN: "EdgeWeight.nonnegative_edges weight g"
    and UD: "StepUniqueDirected pg gvalid" and G: "gvalid g"
begin
interpretation W: EdgeWeight weight .
interpretation M: WeightedEPath_Operations pg pd weight .

lemma isabelle_S_append_bound:
  assumes X: "M.min_value_weight_epath_in_vset g src x S dx"
    and V: "M.min_value_weight_epath_in_vset g src v S dv"
    and R: "is_epath_through_vset g x p v S" and SX: "S x"
  shows "Z_op_le dv (Z_op_plus dx (W.epath_weight g p))"
proof (cases "dx = None")
  case True then show ?thesis by (simp add: Z_op_plus_def Z_op_le_none_r)
next
  case False
  obtain q where Q: "is_epath_through_vset g src q x S" and EQ: "W.epath_weight g q = dx"
    using X False unfolding M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff by blast
  have APP: "is_epath_through_vset g src (q @ p) v S" by (rule is_epath_through_vset_app[OF UD G Q R SX])
  have B: "Z_op_le dv (W.epath_weight g (q @ p))"
    using V APP unfolding M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff by blast
  show ?thesis using B EQ by (simp add: W.epath_weight_app_assoc)
qed

lemma isabelle_relax_lower:
  assumes UV: "u \<noteq> v"
    and INSIDE: "\<And>x. S x \<Longrightarrow> M.min_value_weight_epath g src x (dist x) \<and>
      M.min_value_weight_epath_in_vset g src x S (dist x)"
    and U: "M.min_value_weight_epath_in_vset g src u S (dist u)"
    and V: "M.min_value_weight_epath_in_vset g src v S (dist v)"
    and OLD: "Z_op_le n (dist v)"
    and EDGE: "\<And>e. step_aux g e u v \<Longrightarrow> Z_op_le n (Z_op_plus (dist u) (weight g e))"
    and P: "is_epath_through_vset g src p v (\<lambda>x. S x \<or> x = u)"
  shows "Z_op_le n (W.epath_weight g p)"
proof -
  consider (old) "is_epath_through_vset g src p v S" | (split) a b c where
    "is_epath_through_vset g src a u S" "is_epath_through_vset g u c v S"
    "is_epath_through_vset g u b u (\<lambda>x. S x \<or> x = u)" "p = a @ b @ c"
    using is_epath_through_vset_split[OF UD G P] by blast
  then show ?thesis
  proof cases
    case old
    have L: "Z_op_le (dist v) (W.epath_weight g p)"
      using V old unfolding M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff by blast
    show ?thesis by (rule Z_op_le_trans[OF OLD L])
  next
    case (split a b c)
    have VA: "valid_epath g src a u" and VB: "valid_epath g u b u" and VC: "valid_epath g u c v"
      using split(1-3) unfolding is_epath_through_vset_def by auto
    have NC: "c \<noteq> []" using VC UV valid_epath_nil_inv by blast
    obtain e rest where CEQ: "c = e # rest" using NC by (cases c) auto
    show ?thesis
    proof (cases "rest = []")
      case True
      have SINGLE: "valid_epath g u [e] v" using VC CEQ True by simp
      have E: "step_aux g e u v" by (rule valid_epath_single_inv[OF SINGLE])
      have A: "Z_op_le (dist u) (W.epath_weight g a)"
        using U split(1) unfolding M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff by blast
      have B: "Z_op_le (Some 0) (W.epath_weight g b)" by (rule non_neg_epath[OF NN VB])
      have L: "Z_op_le (Z_op_plus (dist u) (weight g e)) (W.epath_weight g p)"
        using Z_op_plus_mono[OF A Z_op_plus_mono[OF B Z_op_le_refl]]
        by (simp add: split(4) CEQ True W.epath_weight_app_assoc W.epath_weight_single Z_op_plus_O_l)
      show ?thesis by (rule Z_op_le_trans[OF EDGE[OF E] L])
    next
      case False
      have APP: "is_epath_through_vset g u ([e] @ rest) v S" using split(2) CEQ by simp
      obtain x where SX: "S x" and E1: "is_epath_through_vset g u [e] x S"
        and REST: "is_epath_through_vset g x rest v S"
        using is_epath_through_vset_app_inv[OF UD G APP, of] False by auto
      have V1: "valid_epath g u [e] x" using E1 unfolding is_epath_through_vset_def by blast
      have E: "step_aux g e u x" by (rule valid_epath_single_inv[OF V1])
      have B1: "valid_epath g u (b @ [e]) x" by (rule valid_epath_app[OF VB V1])
      have PREFIX: "valid_epath g src (a @ b @ [e]) x" by (rule valid_epath_app[OF VA B1])
      have GX: "M.min_value_weight_epath g src x (dist x)" and TX: "M.min_value_weight_epath_in_vset g src x S (dist x)"
        using INSIDE[OF SX] by auto
      have DX: "Z_op_le (dist x) (W.epath_weight g (a @ b @ [e]))"
        using GX PREFIX unfolding M.min_value_weight_epath_def isabelle_Z_min_default_iff by blast
      have BOUND: "Z_op_le (dist v) (Z_op_plus (dist x) (W.epath_weight g rest))"
        by (rule isabelle_S_append_bound[OF TX V REST SX])
      have LIST: "(a @ b @ [e]) @ rest = p" using split(4) CEQ by (simp add: append_assoc)
      have COST: "Z_op_plus (W.epath_weight g (a @ b @ [e])) (W.epath_weight g rest) = W.epath_weight g p"
        by (subst W.epath_weight_app_assoc[symmetric], subst LIST) (rule refl)
      have L: "Z_op_le (dist v) (W.epath_weight g p)"
        using Z_op_le_trans[OF BOUND Z_op_plus_mono[OF DX Z_op_le_refl]] by (simp only: COST)
      show ?thesis by (rule Z_op_le_trans[OF OLD L])
    qed
  qed
qed

theorem dijkstra_relax_edge_correct:
  assumes SG: "SimpleGraph pg gvalid"
    and INSIDE: "\<And>x. S x \<Longrightarrow> M.min_value_weight_epath g src x (dist x) \<and>
      M.min_value_weight_epath_in_vset g src x S (dist x)"
    and OUTSIDE: "\<And>x. \<not> S x \<Longrightarrow> M.min_value_weight_epath_in_vset g src x S (dist x)"
    and ORDER: "\<And>x y. S x \<Longrightarrow> \<not> S y \<Longrightarrow> Z_op_le (dist x) (dist y)"
    and NU: "\<not> S u" and NV: "\<not> S v" and E: "step_aux g e u v"
  shows "M.min_value_weight_epath_in_vset g src v (\<lambda>x. S x \<or> x = u)
    (Z_op_min (dist v) (Z_op_plus (dist u) (weight g e)))"
proof -
  interpret SG: SimpleGraph pg gvalid by fact
  let ?n = "Z_op_min (dist v) (Z_op_plus (dist u) (weight g e))"
  let ?P = "\<lambda>p. is_epath_through_vset g src p v (\<lambda>x. S x \<or> x = u)"
  have U: "M.min_value_weight_epath_in_vset g src u S (dist u)" by (rule OUTSIDE[OF NU])
  have V: "M.min_value_weight_epath_in_vset g src v S (dist v)" by (rule OUTSIDE[OF NV])
  have UV: "u \<noteq> v" using SG.no_self_loop[OF G] E by metis
  have EDGE: "\<And>f. step_aux g f u v \<Longrightarrow> Z_op_le ?n (Z_op_plus (dist u) (weight g f))"
  proof -
    fix f assume F: "step_aux g f u v"
    have FE: "f = e" by (rule SG.no_multiple_edge[OF G F E])
    show "Z_op_le ?n (Z_op_plus (dist u) (weight g f))" by (subst FE) (rule Z_op_le_min_le_r)
  qed
  have LOWER: "\<forall>p. ?P p \<longrightarrow> Z_op_le ?n (W.epath_weight g p)"
  proof (intro allI impI)
    fix p assume P: "?P p"
    show "Z_op_le ?n (W.epath_weight g p)"
      by (rule isabelle_relax_lower[OF UV INSIDE U V Z_op_le_min_le_l EDGE P])
  qed
  have WIT: "?n = None \<or> (\<exists>p. ?P p \<and> W.epath_weight g p = ?n)"
  proof (cases "?n = None")
    case True then show ?thesis by blast
  next
    case NNONE: False
    have SELECT: "?n = dist v \<or> ?n = Z_op_plus (dist u) (weight g e)"
      by (cases "dist v"; cases "Z_op_plus (dist u) (weight g e)") (auto simp: Z_op_min_def min_def)
    show ?thesis
    proof (cases "?n = dist v")
      case True
      have N: "dist v \<noteq> None" using True NNONE by metis
      obtain p where P: "is_epath_through_vset g src p v S" and EP: "W.epath_weight g p = dist v"
        using V N unfolding M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff by blast
      have NEW: "?P p" by (rule is_epath_through_vset_subset[OF P]) auto
      have EN: "W.epath_weight g p = ?n" using EP True by metis
      show ?thesis using NEW EN by blast
    next
      case False
      then have SUM: "?n = Z_op_plus (dist u) (weight g e)" using SELECT by blast
      have N: "dist u \<noteq> None" using NNONE SUM by (cases "dist u"; cases "weight g e") (auto simp: Z_op_plus_def)
      obtain p where P: "is_epath_through_vset g src p u S" and EP: "W.epath_weight g p = dist u"
        using U N unfolding M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff by blast
      have SINGLE: "is_epath_through_vset g u [e] v S" by (rule is_epath_through_vset_single[OF E])
      have NEW: "?P (p @ [e])" by (rule is_epath_through_vset_union[OF UD G P SINGLE])
      have EN: "W.epath_weight g (p @ [e]) = ?n" using EP SUM by (simp add: W.epath_weight_app_assoc W.epath_weight_single)
      show ?thesis using NEW EN by blast
    qed
  qed
  show ?thesis using LOWER WIT by (simp only: M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff)
qed

theorem dijkstra_relax_edge_correct':
  assumes INSIDE: "\<And>x. S x \<Longrightarrow> M.min_value_weight_epath g src x (dist x) \<and>
      M.min_value_weight_epath_in_vset g src x S (dist x)"
    and OUTSIDE: "\<And>x. \<not> S x \<Longrightarrow> M.min_value_weight_epath_in_vset g src x S (dist x)"
    and ORDER: "\<And>x y. S x \<Longrightarrow> \<not> S y \<Longrightarrow> Z_op_le (dist x) (dist y)"
    and NU: "\<not> S u" and NV: "\<not> S v" and NOEDGE: "\<not> (\<exists>e. step_aux g e u v)"
  shows "M.min_value_weight_epath_in_vset g src v (\<lambda>x. S x \<or> x = u) (dist v)"
proof -
  have V: "M.min_value_weight_epath_in_vset g src v S (dist v)" by (rule OUTSIDE[OF NV])
  show ?thesis
  proof (cases "u = v")
    case True
    have EQ: "M.min_value_weight_epath_in_vset g src v S (dist v) \<longleftrightarrow>
      M.min_value_weight_epath_in_vset g src v (\<lambda>x. S x \<or> x = v) (dist v)"
    proof (rule floyd_warshall_update_end[OF UD G])
      fix x p assume P: "valid_epath g x p x"
      show "Z_op_le (Some 0) (W.epath_weight g p)" by (rule non_neg_loop[OF NN P])
    qed
    have "M.min_value_weight_epath_in_vset g src v (\<lambda>x. S x \<or> x = v) (dist v)" using EQ V by blast
    then show ?thesis using True by simp
  next
    case UV: False
    let ?P = "\<lambda>p. is_epath_through_vset g src p v (\<lambda>x. S x \<or> x = u)"
    have U: "M.min_value_weight_epath_in_vset g src u S (dist u)" by (rule OUTSIDE[OF NU])
    have EDGE: "\<And>e. step_aux g e u v \<Longrightarrow> Z_op_le (dist v) (Z_op_plus (dist u) (weight g e))"
      using NOEDGE by blast
    have LOWER: "\<forall>p. ?P p \<longrightarrow> Z_op_le (dist v) (W.epath_weight g p)"
    proof (intro allI impI)
      fix p assume P: "?P p"
      show "Z_op_le (dist v) (W.epath_weight g p)"
        by (rule isabelle_relax_lower[OF UV INSIDE U V Z_op_le_refl EDGE P])
    qed
    have WIT: "dist v = None \<or> (\<exists>p. ?P p \<and> W.epath_weight g p = dist v)"
    proof (cases "dist v = None")
      case True then show ?thesis by blast
    next
      case False
      obtain p where P: "is_epath_through_vset g src p v S" and E: "W.epath_weight g p = dist v"
        using V False unfolding M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff by blast
      have NEW: "?P p" by (rule is_epath_through_vset_subset[OF P]) auto
      show ?thesis using NEW E by blast
    qed
    show ?thesis using LOWER WIT by (simp only: M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff)
  qed
qed

end
end

end
