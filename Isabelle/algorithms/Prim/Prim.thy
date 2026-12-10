theory Prim
  imports Algorithm_MapLib "GraphLib.prim"
begin

locale emptyGraph = Graph pg + GValid gvalid
  for pg :: "('g,'v,'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" +
  fixes src :: 'v and empty_graph :: 'g
  assumes empty_graph_valid: "gvalid empty_graph"
    and empty_graph_vvalid: "\<And>v. vvalid empty_graph v \<longleftrightarrow> v=src"
    and empty_graph_evalid: "\<And>e. evalid empty_graph e \<longleftrightarrow> False"

record 'g St =
  graph_in_state :: 'g

context Destruct1nPath
begin
context
  fixes tree :: "'g \<Rightarrow> bool" and gvalid :: "'g \<Rightarrow> bool"
    and bijective_listE :: "'g \<Rightarrow> 'e list" and g :: 'g
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and EL: "EListBijective pg gvalid bijective_listE"
    and TR: "Tree pg pd tree" and G: "gvalid g" and C: "connected g"
    and AS: "addEdgeInSubgraph pg gvalid"
begin
interpretation V: GraphValidity_Operations pg gvalid .
interpretation EL: EListBijective pg gvalid bijective_listE by (rule EL)
interpretation SV: StepValid pg by (rule SV)
interpretation SU: StepUniqueUndirected pg gvalid by (rule SU)
interpretation UG: UndirectedGraph pg by (rule UG)
interpretation NE: NoEmptyEdge pg gvalid by (rule NE)
interpretation AS: addEdgeInSubgraph pg gvalid by (rule AS)
interpretation T: Tree pg pd tree by (rule TR)

lemma spanningtree_exist_in_subgraph:
  "\<exists>h. gvalid h \<and> tree h \<and> subgraph_vertex_eq pg pg h g"
proof -
  obtain h where MIN: "min_object_of_subset (\<le>) (V.connected_subgraph_eq g) EL.edge_num h"
    using V.connected_subgraph_eq_exist[OF SV NE EL G C] by blast
  have H: "V.connected_subgraph_eq g h" and BOUND: "\<And>i. V.connected_subgraph_eq g i \<Longrightarrow> EL.edge_num h \<le> EL.edge_num i"
    using MIN unfolding MaxMin.min_object_of_subset_def by blast+
  have HV: "gvalid h" and HC: "connected h" and HS: "subgraph_vertex_eq pg pg h g"
    using H unfolding V.connected_subgraph_eq_def by auto
  interpret HS: subgraph_vertex_eq pg pg h g by fact
  have HS2: "subgraph2 pg pg h g"
    by unfold_locales (use HS.subgraph_vertex HS.subgraph_step_aux in \<open>blast+\<close>)
  have TH: "tree h"
  proof (rule T.tree_decide[OF HC], rule notI)
    assume "\<exists>z es. es \<noteq> [] \<and> is_simple_epath h z es z"
    then obtain z es where N: "es \<noteq> []" and P0: "is_simple_epath h z es z" by blast
    obtain e p where EQ: "es = e # p" using N by (cases es) auto
    have P: "valid_epath h z (e # p) z" and D: "distinct (e # p)" using P0 EQ unfolding is_simple_epath_def by auto
    obtain v where E: "step_aux h e z v" and REST: "valid_epath h v p z"
      using valid_epath_cons_inv[OF P] by blast
    obtain i where IV: "gvalid i" and ADD: "addEdge pg pg i h z v e"
      and IZ: "vvalid i z" and IV': "vvalid i v" and NI: "\<not> evalid i e"
      using AS.remove_edge_in_subgraph[OF G HV HS2 SV.step_vvalid1[OF E] SV.step_vvalid2[OF E] SV.step_evalid[OF E] E] by blast
    interpret ADD: addEdge pg pg i h z v e by fact
    have NP: "e \<notin> set p" using D by simp
    have RESTI: "valid_epath i v p z" by (rule addEdge2_valid_epath_new_to_old[OF ADD REST NP])
    have REVI: "valid_epath i z (rev p) v" by (rule valid_epath_rev[OF UG RESTI])
    have RZV: "reachable i z v" by (rule valid_epath_reachable[OF REVI])
    have RVZ: "reachable i v z" by (rule valid_epath_reachable[OF RESTI])
    have EDGE: "\<And>f x y. step_aux h f x y \<Longrightarrow> reachable i x y"
    proof -
      fix f x y assume F: "step_aux h f x y"
      show "reachable i x y"
      proof (cases "f = e")
        case True
        have F': "step_aux h e x y" using F True by simp
        show ?thesis using SU.step_aux_unique_undirected[OF HV F' E] RZV RVZ by blast
      next
        case False
        have "step_aux i f x y" by (rule addEdge2_keep_step[OF ADD F False])
        then show ?thesis by (rule step_trivial[THEN step_rt])
      qed
    qed
    have STEP: "\<And>x y. step h x y \<Longrightarrow> reachable i x y" using EDGE unfolding step_def by blast
    have REACH: "\<And>x y. reachable h x y \<Longrightarrow> reachable i x y"
    proof -
      fix x y assume R: "reachable h x y"
      show "reachable i x y" using R unfolding reachable_def
      proof (induction rule: rtranclp_induct)
        case base then show ?case by simp
      next
        case (step a b)
        have AB: "rtranclp (step i) a b" using STEP[OF step.hyps(2)] unfolding reachable_def .
        show ?case by (rule rtranclp_trans[OF step.IH AB])
      qed
    qed
    have CI: "connected i" unfolding connected_def
    proof (intro allI impI)
      fix x y assume X: "vvalid i x" and Y: "vvalid i y"
      have XH: "vvalid h x" and YH: "vvalid h y" using X Y ADD.addEdge_vvalid by blast+
      have "reachable h x y" using HC XH YH unfolding connected_def by blast
      then show "reachable i x y" by (rule REACH)
    qed
    have VI: "\<And>x. vvalid i x \<longleftrightarrow> vvalid h x" using ADD.addEdge_vvalid IZ IV' by blast
    have SI: "subgraph_vertex_eq pg pg i g"
      by unfold_locales (use VI HS.subgraph_vertex HS.subgraph_step_aux ADD.addEdge_step_aux in \<open>blast+\<close>)
    have IC: "V.connected_subgraph_eq g i" using IV CI SI unfolding V.connected_subgraph_eq_def by blast
    have PERM: "mset (bijective_listE h) = mset (e # bijective_listE i)"
      by (rule Graph.addEdge_elist_permutation[OF ADD NI EL.bijective_listE_NoDup[OF IV] _ EL.bijective_listE_NoDup[OF HV]])
        (use EL.bijective_edges[OF IV] EL.bijective_edges[OF HV] in auto)
    have LEN: "length (bijective_listE h) = Suc (length (bijective_listE i))"
      using mset_eq_length[OF PERM] by simp
    show False using BOUND[OF IC] LEN by (simp add: EL.edge_num_def Zlength_def)
  qed
  show ?thesis using HV TH HS by blast
qed

context
  fixes weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option"
begin
interpretation W: TotalWeight_Operations bijective_listE weight .
interpretation M: MST_Operations pg gvalid bijective_listE weight tree .

theorem connected_have_mst_in_subgraph: "\<exists>h. M.is_mst g h"
proof -
  let ?sum = "\<lambda>xs. foldr Z_op_plus (map (weight g) xs) (Some 0)"
  let ?legal = "\<lambda>h. gvalid h \<and> tree h \<and> subgraph_vertex_eq pg pg h g"
  have COMM: "\<And>x y z. Z_op_plus (weight g x) (Z_op_plus (weight g y) z) =
    Z_op_plus (weight g y) (Z_op_plus (weight g x) z)"
    by (case_tac "weight g x"; case_tac "weight g y"; case_tac z)
      (simp_all add: Z_op_plus_def algebra_simps)
  interpret F: comp_fun_commute "\<lambda>e. Z_op_plus (weight g e)"
    by unfold_locales (rule ext, simp only: comp_apply, rule COMM)
  have FOLD: "\<And>xs. ?sum xs = fold_mset (\<lambda>e. Z_op_plus (weight g e)) (Some 0) (mset xs)"
  proof -
    fix xs
    show "?sum xs = fold_mset (\<lambda>e. Z_op_plus (weight g e)) (Some 0) (mset xs)"
      by (induction xs) (simp_all add: F.fold_mset_add_mset)
  qed
  have PERM: "\<And>xs ys. mset xs = mset ys \<Longrightarrow> ?sum xs = ?sum ys"
    by (simp add: FOLD)
  obtain xss where COMPLETE: "\<forall>ys. distinct ys \<longrightarrow> set ys \<subseteq> set (bijective_listE g) \<longrightarrow>
    (\<exists>xs\<in>set xss. mset xs = mset ys)"
    using Nodup_all_sublists[OF EL.bijective_listE_NoDup[OF G]] by blast
  let ?represented = "\<lambda>xs. xs \<in> set xss \<and> (\<exists>h. ?legal h \<and> mset xs = mset (bijective_listE h))"
  have EDGES: "\<And>h. ?legal h \<Longrightarrow> set (bijective_listE h) \<subseteq> set (bijective_listE g)"
  proof -
    fix h assume H: "?legal h"
    have HV: "gvalid h" and SUB: "subgraph_vertex_eq pg pg h g" using H by auto
    interpret S: subgraph_vertex_eq pg pg h g by fact
    show "set (bijective_listE h) \<subseteq> set (bijective_listE g)"
    proof
      fix e assume "e \<in> set (bijective_listE h)"
      then have EV: "evalid h e" using EL.bijective_edges[OF HV] by blast
      obtain x y where E: "step_aux h e x y" using NE.no_empty_edge[OF HV EV] by blast
      have "evalid g e" by (rule SV.step_evalid[OF S.subgraph_step_aux[OF E]])
      then show "e \<in> set (bijective_listE g)" using EL.bijective_edges[OF G] by blast
    qed
  qed
  obtain h0 where H0: "?legal h0" using spanningtree_exist_in_subgraph by blast
  have D0: "distinct (bijective_listE h0)" by (rule EL.bijective_listE_NoDup) (use H0 in blast)
  obtain l0 where IN0: "l0 \<in> set xss" and P0: "mset l0 = mset (bijective_listE h0)"
    using COMPLETE D0 EDGES[OF H0] by blast
  have R0: "?represented l0" using IN0 P0 H0 by blast
  have FINMIN: "\<exists>lm. min_object_of_subset Z_op_le ?represented ?sum lm"
    by (rule Z_op_finite_min[where P="?represented" and f="?sum" and xs=xss and x=l0, OF IN0 R0]) blast
  obtain lm where MIN: "min_object_of_subset Z_op_le ?represented ?sum lm" using FINMIN by blast
  have REPR: "?represented lm" and BOUND: "\<And>l. ?represented l \<Longrightarrow> Z_op_le (?sum lm) (?sum l)"
    using MIN unfolding MaxMin.min_object_of_subset_def by blast+
  obtain hm where HM: "?legal hm" and PM: "mset lm = mset (bijective_listE hm)" using REPR by blast
  have MST: "M.is_mst g hm"
    unfolding M.is_mst_def MaxMin.min_object_of_subset_def
  proof (rule conjI)
    show "?legal hm" by (rule HM)
  next
    show "\<forall>h. ?legal h \<longrightarrow> Z_op_le (W.total_weight g hm) (W.total_weight g h)"
    proof (intro allI impI)
      fix h assume H: "?legal h"
      have DH: "distinct (bijective_listE h)" by (rule EL.bijective_listE_NoDup) (use H in blast)
      obtain lh where INH: "lh \<in> set xss" and PH: "mset lh = mset (bijective_listE h)"
        using COMPLETE DH EDGES[OF H] by blast
      have RH: "?represented lh" using INH PH H by blast
      show "Z_op_le (W.total_weight g hm) (W.total_weight g h)"
        using BOUND[OF RH] PERM[OF PM] PERM[OF PH] by (simp only: W.total_weight_def)
    qed
  qed
  show ?thesis using MST by blast
qed

end
end
end

context Destruct1nPath
begin
context
  fixes gvalid :: "'g \<Rightarrow> bool" and tree :: "'g \<Rightarrow> bool"
    and bijective_listE :: "'g \<Rightarrow> 'e list" and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option" and g :: 'g
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and EL: "EListBijective pg gvalid bijective_listE"
    and AS: "addEdgeInSubgraph pg gvalid" and TR: "Tree pg pd tree" and G: "gvalid g"
begin
interpretation SV: StepValid pg by (rule SV)
interpretation SU: StepUniqueUndirected pg gvalid by (rule SU)
interpretation UG: UndirectedGraph pg by (rule UG)
interpretation EL: EListBijective pg gvalid bijective_listE by (rule EL)
interpretation AS: addEdgeInSubgraph pg gvalid by (rule AS)
interpretation T: Tree pg pd tree by (rule TR)
interpretation W: TotalWeight_Operations bijective_listE weight .
interpretation M: MST_Operations pg gvalid bijective_listE weight tree .

lemma prim_step_in_subgraph:
  assumes STATE: "gvalid g1 \<and> tree g1 \<and> (\<exists>y1. M.is_mst g y1 \<and> subgraph2 pg pg g1 y1)"
    and E: "step_aux g e u v" and U: "vvalid g1 u" and V: "\<not> vvalid g1 v"
    and ADD: "addEdge pg pg g1 g2 u v e"
    and MIN: "min_object_of_subset Z_op_le
      (\<lambda>a. \<exists>x y. vvalid g1 x \<and> \<not> vvalid g1 y \<and> step_aux g a x y) (weight g) e"
  shows "\<exists>y2. M.is_mst g y2 \<and> subgraph2 pg pg g2 y2"
proof -
  obtain y1 where MST: "M.is_mst g y1" and SUB: "subgraph2 pg pg g1 y1" using STATE by blast
  interpret SUB: subgraph2 pg pg g1 y1 by fact
  have Y: "gvalid y1" and TY: "tree y1" and SR: "subgraph_vertex_eq pg pg y1 g"
    using M.is_mst_legal[OF MST] by auto
  interpret SR: subgraph_vertex_eq pg pg y1 g by fact
  have YSUB: "subgraph2 pg pg y1 g"
    by unfold_locales (use SR.subgraph_vertex SR.subgraph_step_aux in \<open>blast+\<close>)
  interpret ADD: addEdge pg pg g1 g2 u v e by fact
  have UY: "vvalid y1 u" by (rule SUB.subgraph2_vertex[OF U])
  have VR: "vvalid g v" by (rule SV.step_vvalid2[OF E])
  have VY: "vvalid y1 v" using SR.subgraph_vertex VR by blast
  show ?thesis
  proof (cases "evalid y1 e")
    case True
    have EY: "step_aux y1 e u v" by (rule M.mst_edge_step[OF NE SU UG G MST True E])
    have ER: "step_aux y1 e v u" by (rule UG.step_sym[OF EY])
    have SUB2: "subgraph2 pg pg g2 y1"
    proof
      fix z assume Z: "vvalid g2 z"
      have "vvalid g1 z \<or> z = u \<or> z = v" using Z ADD.addEdge_vvalid by blast
      then show "vvalid y1 z" using SUB.subgraph2_vertex UY VY by blast
    next
      fix z w b assume B: "step_aux g2 b z w"
      have "step_aux g1 b z w \<or> (b = e \<and> ((z = u \<and> w = v) \<or> (z = v \<and> w = u)))"
        using B ADD.addEdge_step_aux by blast
      then show "step_aux y1 b z w" using SUB.subgraph2_step_aux EY ER by blast
    qed
    show ?thesis using MST SUB2 by blast
  next
    case NY: False
    obtain h where H: "gvalid h" and ADD1: "addEdge pg pg y1 h u v e" and HSUB: "subgraph2 pg pg h g"
      using AS.add_original_edge_in_subgraph[OF G Y YSUB E UY VY NY] by blast
    interpret ADD1: addEdge pg pg y1 h u v e by fact
    obtain p where P: "is_simple_epath h u p u" and EP: "e \<in> set p"
      using tree_addEdge_have_circuit[OF SV SU TR Y TY UY VY NY ADD1] by blast
    have EH: "step_aux h e u v" by (rule addEdge2_new_step_uv[OF ADD1])
    obtain x y a where X: "vvalid g1 x" and YOUT: "\<not> vvalid g1 y" and A: "step_aux h a x y"
      and AP: "a \<in> set p" and ANE: "a \<noteq> e"
      using circuit_have_pair_cross_edge[OF SU UG H U V EH EP P] by blast
    obtain i where I: "gvalid i" and ADD2: "addEdge pg pg i h x y a"
      and IX: "vvalid i x" and IY: "vvalid i y" and NA: "\<not> evalid i a"
      using AS.remove_edge_in_subgraph[OF G H HSUB SV.step_vvalid1[OF A] SV.step_vvalid2[OF A] SV.step_evalid[OF A] A] by blast
    interpret ADD2: addEdge pg pg i h x y a by fact
    have UV: "vvalid y1 u \<and> vvalid y1 v \<and> \<not> evalid y1 e" using UY VY NY by blast
    have TI: "tree i" by (rule addEdge2_delete_circuit_tree[OF SV SU UG TR Y H TY UV ADD1 NA ADD2 P EP AP ANE])
    have VH: "\<And>z. vvalid h z \<longleftrightarrow> vvalid y1 z" by (rule addEdge2_vvalid_iff[OF ADD1 UY VY])
    have VI: "\<And>z. vvalid h z \<longleftrightarrow> vvalid i z" by (rule addEdge2_vvalid_iff[OF ADD2 IX IY])
    have ER: "step_aux g e v u" by (rule UG.step_sym[OF E])
    have SI: "subgraph_vertex_eq pg pg i g"
    proof
      fix z show "vvalid i z \<longleftrightarrow> vvalid g z" using VI[of z] VH[of z] SR.subgraph_vertex[of z] by blast
    next
      fix z w b assume B: "step_aux i b z w"
      have BH: "step_aux h b z w" by (rule addEdge2_old_step[OF ADD2 B])
      have "step_aux y1 b z w \<or> (b = e \<and> ((z = u \<and> w = v) \<or> (z = v \<and> w = u)))"
        using BH ADD1.addEdge_step_aux by blast
      then show "step_aux g b z w" using SR.subgraph_step_aux E ER by blast
    qed
    have AY: "step_aux y1 a x y" by (rule addEdge2_keep_step[OF ADD1 A ANE])
    have AR: "step_aux g a x y" by (rule SR.subgraph_step_aux[OF AY])
    have WE: "Z_op_le (weight g e) (weight g a)" using MIN X YOUT AR
      unfolding MaxMin.min_object_of_subset_def by blast
    have H1: "W.total_weight g h = Z_op_plus (weight g e) (W.total_weight g y1)"
      by (rule W.isabelle_total_weight_addEdge[OF EL Y H NY ADD1])
    have H2: "W.total_weight g h = Z_op_plus (weight g a) (W.total_weight g i)"
      by (rule W.isabelle_total_weight_addEdge[OF EL I H NA ADD2])
    have SUM: "Z_op_plus (weight g e) (W.total_weight g y1) = Z_op_plus (weight g a) (W.total_weight g i)"
      using H1 H2 by metis
    have INAY: "a \<in> set (bijective_listE y1)" using EL.bijective_edges[OF Y] SV.step_evalid[OF AY] by blast
    have LE: "Z_op_le (W.total_weight g i) (W.total_weight g y1)"
    proof (rule isabelle_option_weight_exchange[OF WE SUM])
      assume N: "weight g a = None"
      show "W.total_weight g y1 = None" by (rule W.isabelle_total_weight_none[OF INAY N])
    qed
    have MY: "\<And>b. gvalid b \<and> tree b \<and> subgraph_vertex_eq pg pg b g \<Longrightarrow>
      Z_op_le (W.total_weight g y1) (W.total_weight g b)"
      using MST unfolding M.is_mst_def MaxMin.min_object_of_subset_def by blast
    have MI: "M.is_mst g i" unfolding M.is_mst_def MaxMin.min_object_of_subset_def
    proof (rule conjI)
      show "gvalid i \<and> tree i \<and> subgraph_vertex_eq pg pg i g" using I TI SI by blast
    next
      show "\<forall>b. gvalid b \<and> tree b \<and> subgraph_vertex_eq pg pg b g \<longrightarrow>
        Z_op_le (W.total_weight g i) (W.total_weight g b)"
      proof (intro allI impI)
        fix b assume B: "gvalid b \<and> tree b \<and> subgraph_vertex_eq pg pg b g"
        show "Z_op_le (W.total_weight g i) (W.total_weight g b)" by (rule Z_op_le_trans[OF LE MY[OF B]])
      qed
    qed
    have NOA: "\<And>z w. \<not> step_aux g1 a z w"
    proof -
      fix z w show "\<not> step_aux g1 a z w"
      proof
        assume S: "step_aux g1 a z w"
        have SY: "step_aux y1 a z w" by (rule SUB.subgraph2_step_aux[OF S])
        have RR: "step_aux g a z w" by (rule SR.subgraph_step_aux[OF SY])
        show False using SU.step_aux_unique_undirected[OF G RR AR] SV.step_vvalid1[OF S] SV.step_vvalid2[OF S] YOUT by blast
      qed
    qed
    have SUB2: "subgraph2 pg pg g2 i"
    proof
      fix z assume Z: "vvalid g2 z"
      have "vvalid y1 z" using Z ADD.addEdge_vvalid SUB.subgraph2_vertex UY VY by blast
      then show "vvalid i z" using VH VI by blast
    next
      fix z w b assume B: "step_aux g2 b z w"
      consider (old) "step_aux g1 b z w" | (uv) "b = e" "z = u" "w = v" | (vu) "b = e" "z = v" "w = u"
        using B ADD.addEdge_step_aux by blast
      then show "step_aux i b z w"
      proof cases
        case old
        have N: "b \<noteq> a" using old NOA by blast
        have SY: "step_aux y1 b z w" by (rule SUB.subgraph2_step_aux[OF old])
        have SH: "step_aux h b z w" by (rule addEdge2_old_step[OF ADD1 SY])
        show ?thesis by (rule addEdge2_keep_step[OF ADD2 SH N])
      next
        case uv
        have EI: "step_aux i e u v" by (rule addEdge2_keep_step[OF ADD2 EH]) (use ANE in blast)
        show ?thesis using uv EI by simp
      next
        case vu
        have EV: "step_aux h e v u" by (rule UG.step_sym[OF EH])
        have EI: "step_aux i e v u" by (rule addEdge2_keep_step[OF ADD2 EV]) (use ANE in blast)
        show ?thesis using vu EI by simp
      qed
    qed
    show ?thesis using MI SUB2 by blast
  qed
qed

end
end

context Destruct1nPath
begin
context
  fixes gvalid :: "'g \<Rightarrow> bool" and tree :: "'g \<Rightarrow> bool"
    and bijective_listE :: "'g \<Rightarrow> 'e list" and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option"
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and EL: "EListBijective pg gvalid bijective_listE" and TR: "Tree pg pd tree"
begin
interpretation SV: StepValid pg by (rule SV)
interpretation NE: NoEmptyEdge pg gvalid by (rule NE)
interpretation EL: EListBijective pg gvalid bijective_listE by (rule EL)
interpretation T: Tree pg pd tree by (rule TR)
interpretation W: TotalWeight_Operations bijective_listE weight .
interpretation M: MST_Operations pg gvalid bijective_listE weight tree .

lemma isabelle_spanning_subtree_mst:
  assumes HV: "gvalid h" and HT: "tree h" and SAME: "subgraph_vertex_eq pg pg h g"
    and MY: "M.is_mst g y" and SUB: "subgraph2 pg pg h y"
  shows "M.is_mst g h"
proof -
  have Y: "gvalid y" and TY: "tree y" and YSAME: "subgraph_vertex_eq pg pg y g"
    using M.is_mst_legal[OF MY] by auto
  interpret SAME: subgraph_vertex_eq pg pg h g by (rule SAME)
  interpret YSAME: subgraph_vertex_eq pg pg y g by (rule YSAME)
  interpret SUB: subgraph2 pg pg h y by (rule SUB)
  have EDGES: "evalid h e \<longleftrightarrow> evalid y e" for e
  proof
    assume E: "evalid h e"
    obtain u v where E': "step_aux h e u v" using NE.no_empty_edge[OF HV E] by blast
    show "evalid y e" by (rule SV.step_evalid[OF SUB.subgraph2_step_aux[OF E']])
  next
    assume E: "evalid y e"
    obtain u v where E': "step_aux y e u v" using NE.no_empty_edge[OF Y E] by blast
    have U: "vvalid h u" and V: "vvalid h v"
      using SV.step_vvalid1[OF E'] SV.step_vvalid2[OF E']
        SAME.subgraph_vertex YSAME.subgraph_vertex by blast+
    show "evalid h e"
    proof (rule ccontr)
      assume NO: "\<not> evalid h e"
      have STEP: "step h x z \<Longrightarrow> step_without y e x z" for x z
      proof -
        assume S: "step h x z"
        obtain a where A: "step_aux h a x z" using S unfolding step_def by blast
        have AE: "a\<noteq>e" using SV.step_evalid[OF A] NO by blast
        show ?thesis using SUB.subgraph2_step_aux[OF A] AE unfolding step_without_def by blast
      qed
      have R: "reachable h u v" using T.tree_connected[OF HT] U V unfolding connected_def by blast
      have MONO: "step h \<le> step_without y e" using STEP by (auto simp: le_fun_def)
      have RR: "rtranclp (step h) u v" using R unfolding reachable_def .
      have RW: "reachable_without y e u v"
        unfolding reachable_without_def
        by (rule rtranclp_mono[THEN predicate2D, OF MONO RR])
      show False using tree_edge_is_bridge[OF TR SU UG Y TY E'] RW by blast
    qed
  qed
  have SET: "set (bijective_listE h)=set (bijective_listE y)"
    using EL.bijective_edges[OF HV] EL.bijective_edges[OF Y] EDGES by auto
  have MS: "mset (bijective_listE h)=mset (bijective_listE y)"
    using SET set_eq_iff_mset_eq_distinct[OF EL.bijective_listE_NoDup[OF HV] EL.bijective_listE_NoDup[OF Y]] by blast
  have WEIGHT: "W.total_weight g h=W.total_weight g y"
    unfolding W.total_weight_def by (rule W.isabelle_edge_sum_mset[OF MS])
  have BOUND: "\<And>q. gvalid q \<and> tree q \<and> subgraph_vertex_eq pg pg q g \<Longrightarrow>
    Z_op_le (W.total_weight g y) (W.total_weight g q)"
    using MY unfolding M.is_mst_def min_object_of_subset_def by blast
  show ?thesis using HV HT SAME BOUND
    unfolding M.is_mst_def min_object_of_subset_def WEIGHT by blast
qed

end
end

locale Prim_Operations = FiniteGraph_Operations pg listV + EdgeWeight weight
  for pg :: "('g,'v,'e) graph_data" and listV :: "'g \<Rightarrow> 'v list"
    and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option" +
  fixes g :: 'g and empty_graph :: 'g
begin

definition initSt :: "'g St" where
  "initSt = \<lparr>graph_in_state=empty_graph\<rparr>"

definition is_cut_edge :: "'g St \<Rightarrow> 'e \<Rightarrow> bool" where
  "is_cut_edge s e \<longleftrightarrow> (\<exists>u v. vvalid (graph_in_state s) u \<and>
    \<not> vvalid (graph_in_state s) v \<and> step_aux g e u v)"

definition get_min_cut_edge :: "('g St \<Rightarrow> 'e \<Rightarrow> bool) \<Rightarrow> ('g St,'e) program" where
  "get_min_cut_edge f = get (\<lambda>s e. min_object_of_subset Z_op_le (is_cut_edge s) (weight g) e)"

definition add_to_mst :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> ('g St,unit) program" where
  "add_to_mst u v e = update (\<lambda>s1 s2. addEdge pg pg (graph_in_state s1) (graph_in_state s2) u v e)"

definition Prim_body :: "('g St,unit) program" where
  "Prim_body = StateRelMonad.bind (get_min_cut_edge is_cut_edge) (\<lambda>e.
    StateRelMonad.bind (get (\<lambda>s (u,v). vvalid (graph_in_state s) u \<and>
      \<not> vvalid (graph_in_state s) v \<and> step_aux g e u v)) (\<lambda>x.
      add_to_mst (fst x) (snd x) e))"

definition Prim :: "('g St,unit) program" where
  "Prim = whileP (\<lambda>s. \<exists>e. is_cut_edge s e) Prim_body"

definition Prim2 :: "('g St,unit) program" where
  "Prim2 = range_iter 0 (Zlength (cleaned_listV g) - 1) (\<lambda>_ _. Prim_body) ()"

end

context Destruct1nPath
begin
context
  fixes gvalid :: "'g \<Rightarrow> bool" and tree :: "'g \<Rightarrow> bool" and src :: 'v and empty_graph :: 'g
  assumes SV: "StepValid pg" and EG: "emptyGraph pg gvalid src empty_graph" and TR: "Tree pg pd tree"
begin
interpretation SV: StepValid pg by (rule SV)
interpretation EG: emptyGraph pg gvalid src empty_graph by (rule EG)
interpretation T: Tree pg pd tree by (rule TR)

lemma state_to_tree_init: "tree empty_graph"
proof (rule T.tree_decide)
  show "connected empty_graph" unfolding connected_def
    by (auto simp: EG.empty_graph_vvalid reachable_def)
  show "\<not> (\<exists>u p. p\<noteq>[] \<and> is_simple_epath empty_graph u p u)"
  proof
    assume "\<exists>u p. p\<noteq>[] \<and> is_simple_epath empty_graph u p u"
    then obtain u e es where P: "valid_epath empty_graph u (e#es) u"
      by (auto simp: is_simple_epath_def neq_Nil_conv)
    obtain v where E: "step_aux empty_graph e u v" using valid_epath_cons_inv[OF P] by blast
    show False using SV.step_evalid[OF E] EG.empty_graph_evalid by blast
  qed
qed

end
end

locale Prim_Context = Prim_Operations pg listV weight g empty_graph +
  Destruct1nPath pg pd empty_path single_path concat_path destruct_1n_path
  for pg :: "('g,'v,'e) graph_data" and listV :: "'g \<Rightarrow> 'v list"
    and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option" and g :: 'g and empty_graph :: 'g
    and pd :: "('g,'v,'e,'p) path_data" and empty_path :: "'v \<Rightarrow> 'p"
    and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p" and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and destruct_1n_path :: "'g \<Rightarrow> 'p \<Rightarrow> ('p,'e,'v) PathConsView" +
  fixes gvalid :: "'g \<Rightarrow> bool" and tree :: "'g \<Rightarrow> bool" and bijective_listE :: "'g \<Rightarrow> 'e list" and src :: 'v
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and EL: "EListBijective pg gvalid bijective_listE" and TR: "Tree pg pd tree"
    and G: "gvalid g" and C: "connected g" and SRC: "vvalid g src"
    and AS: "addEdgeInSubgraph pg gvalid" and AG: "addEdgeGValid pg gvalid"
    and EG: "emptyGraph pg gvalid src empty_graph"
begin
interpretation SV: StepValid pg by (rule SV)
interpretation NE: NoEmptyEdge pg gvalid by (rule NE)
interpretation SU: StepUniqueUndirected pg gvalid by (rule SU)
interpretation UG: UndirectedGraph pg by (rule UG)
interpretation EL: EListBijective pg gvalid bijective_listE by (rule EL)
interpretation T: Tree pg pd tree by (rule TR)
interpretation AS: addEdgeInSubgraph pg gvalid by (rule AS)
interpretation AG: addEdgeGValid pg gvalid by (rule AG)
interpretation EG: emptyGraph pg gvalid src empty_graph by (rule EG)
interpretation M: MST_Operations pg gvalid bijective_listE weight tree .

abbreviation isabelle_invariant where
  "isabelle_invariant st \<equiv> (tree (graph_in_state st) \<and>
    (\<exists>y. M.is_mst g y \<and> subgraph2 pg pg (graph_in_state st) y)) \<and>
    gvalid (graph_in_state st) \<and> vvalid (graph_in_state st) src"

lemma isabelle_init_invariant: "isabelle_invariant initSt"
proof -
  obtain y where MY: "M.is_mst g y"
    using connected_have_mst_in_subgraph[OF SV NE SU UG EL TR G C AS] by blast
  have Y: "gvalid y" and SAME: "subgraph_vertex_eq pg pg y g" using M.is_mst_legal[OF MY] by auto
  interpret SAME: subgraph_vertex_eq pg pg y g by (rule SAME)
  have SUB: "subgraph2 pg pg empty_graph y"
  proof
    fix v assume V: "vvalid empty_graph v"
    have VS: "v=src" using EG.empty_graph_vvalid V by blast
    show "vvalid y v" using SAME.subgraph_vertex SRC VS by blast
  next
    fix x z e assume E: "step_aux empty_graph e x z"
    have "evalid empty_graph e" by (rule SV.step_evalid[OF E])
    then show "step_aux y e x z" using EG.empty_graph_evalid by blast
  qed
  show ?thesis using state_to_tree_init[OF SV EG TR] MY SUB EG.empty_graph_valid EG.empty_graph_vvalid
    by (auto simp: initSt_def)
qed

lemma isabelle_body_invariant:
  "Hoare isabelle_invariant Prim_body (\<lambda>_. isabelle_invariant)"
proof -
  have STEP: "isabelle_invariant en"
    if I: "isabelle_invariant st"
      and MIN: "min_object_of_subset Z_op_le (is_cut_edge st) (weight g) e"
      and U: "vvalid (graph_in_state st) u" and V: "\<not> vvalid (graph_in_state st) v"
      and E: "step_aux g e u v"
      and ADD: "addEdge pg pg (graph_in_state st) (graph_in_state en) u v e" for st en u v e
  proof -
    have H: "gvalid (graph_in_state st)" and TREE: "tree (graph_in_state st)"
      and SRC0: "vvalid (graph_in_state st) src"
      and EX: "\<exists>y. M.is_mst g y \<and> subgraph2 pg pg (graph_in_state st) y" using I by blast+
    obtain y where MY: "M.is_mst g y" and SUB: "subgraph2 pg pg (graph_in_state st) y" using EX by blast
    interpret SUB: subgraph2 pg pg "graph_in_state st" y by (rule SUB)
    have Y: "gvalid y" and YS: "subgraph_vertex_eq pg pg y g" using M.is_mst_legal[OF MY] by auto
    interpret YS: subgraph_vertex_eq pg pg y g by (rule YS)
    have NEW: "\<exists>y'. M.is_mst g y' \<and> subgraph2 pg pg (graph_in_state en) y'"
      apply (rule prim_step_in_subgraph[OF SV NE SU UG EL AS TR G _ E U V ADD])
       using I apply blast
      using MIN apply (simp add: is_cut_edge_def[abs_def])
      done
    have FRESH: "\<not> evalid (graph_in_state st) e"
    proof
      assume OLD: "evalid (graph_in_state st) e"
      obtain x z where XZ: "step_aux (graph_in_state st) e x z" using NE.no_empty_edge[OF H OLD] by blast
      have YEDGE: "step_aux y e x z" by (rule SUB.subgraph2_step_aux[OF XZ])
      have GEDGE: "step_aux g e x z" by (rule YS.subgraph_step_aux[OF YEDGE])
      have "(x=u \<and> z=v) \<or> (x=v \<and> z=u)" using SU.step_aux_unique_undirected[OF G GEDGE E] by blast
      then show False using SV.step_vvalid1[OF XZ] SV.step_vvalid2[OF XZ] V by blast
    qed
    have NT: "tree (graph_in_state en)"
      by (rule addEdge_tree[where tree=tree and gvalid=gvalid, OF TR SV UG])
        (rule H, rule U, rule V, rule FRESH, rule ADD, rule TREE)
    have NV: "gvalid (graph_in_state en)" by (rule AG.addEdge_gvalid[OF H ADD])
    interpret A: addEdge pg pg "graph_in_state st" "graph_in_state en" u v e by (rule ADD)
    have NS: "vvalid (graph_in_state en) src" using SRC0 A.addEdge_vvalid by blast
    show ?thesis using NT NEW NV NS by blast
  qed
  show ?thesis using STEP
    unfolding Hoare_def Prim_body_def get_min_cut_edge_def add_to_mst_def StateRelMonad.bind_def get_def update_def
    by (auto split: prod.splits; blast)
qed

lemma isabelle_invariant_no_cut:
  assumes I: "isabelle_invariant st" and STOP: "\<not> (\<exists>e. is_cut_edge st e)"
  shows "M.is_mst g (graph_in_state st)"
proof -
  have H: "gvalid (graph_in_state st)" and TREE: "tree (graph_in_state st)"
    and SRC0: "vvalid (graph_in_state st) src"
    and EX: "\<exists>y. M.is_mst g y \<and> subgraph2 pg pg (graph_in_state st) y" using I by blast+
  obtain y where MY: "M.is_mst g y" and SUB: "subgraph2 pg pg (graph_in_state st) y" using EX by blast
  interpret SUB: subgraph2 pg pg "graph_in_state st" y by (rule SUB)
  have SAME: "subgraph_vertex_eq pg pg y g" using M.is_mst_legal[OF MY] by blast
  interpret SAME: subgraph_vertex_eq pg pg y g by (rule SAME)
  have CLOSED: "step g x z \<Longrightarrow> vvalid (graph_in_state st) x \<Longrightarrow> vvalid (graph_in_state st) z" for x z
    using STOP unfolding step_def is_cut_edge_def by blast
  have ALL: "vvalid g v \<Longrightarrow> vvalid (graph_in_state st) v" for v
  proof -
    assume V: "vvalid g v"
    have R: "reachable g src v" using C SRC V unfolding connected_def by blast
    show ?thesis using R SRC0 unfolding reachable_def
      by (induction rule: rtranclp_induct) (auto intro: CLOSED)
  qed
  have VEQ: "subgraph_vertex_eq pg pg (graph_in_state st) g"
  proof
    fix v show "vvalid (graph_in_state st) v \<longleftrightarrow> vvalid g v"
      using ALL SUB.subgraph2_vertex SAME.subgraph_vertex by blast
  next
    fix x z e assume E: "step_aux (graph_in_state st) e x z"
    show "step_aux g e x z" by (rule SAME.subgraph_step_aux[OF SUB.subgraph2_step_aux[OF E]])
  qed
  show ?thesis by (rule isabelle_spanning_subtree_mst[OF SV NE SU UG EL TR H TREE VEQ MY SUB])
qed

theorem Prim_correct:
  "Hoare (\<lambda>st. st=initSt) Prim (\<lambda>_ st. M.is_mst g (graph_in_state st))"
proof -
  have BODY: "Hoare (\<lambda>st. (\<exists>e. is_cut_edge st e) \<and> isabelle_invariant st) Prim_body (\<lambda>_. isabelle_invariant)"
    using isabelle_body_invariant unfolding Hoare_def by blast
  have LOOP: "Hoare isabelle_invariant Prim (\<lambda>_ st. isabelle_invariant st \<and> \<not> (\<exists>e. is_cut_edge st e))"
    unfolding Prim_def by (rule StateRelHoare.Hoare_whileP[OF BODY])
  show ?thesis
  proof (rule StateRelHoare.Hoare_conseq)
    show "\<And>st. st=initSt \<Longrightarrow> isabelle_invariant st" using isabelle_init_invariant by simp
    show "\<And>r st. isabelle_invariant st \<and> \<not> (\<exists>e. is_cut_edge st e) \<Longrightarrow> M.is_mst g (graph_in_state st)"
      using isabelle_invariant_no_cut by blast
    show "Hoare isabelle_invariant Prim (\<lambda>_ st. isabelle_invariant st \<and> \<not> (\<exists>e. is_cut_edge st e))" by (rule LOOP)
  qed
qed

context
  assumes FG: "FiniteGraph pg listV gvalid"
begin
interpretation FG: FiniteGraph pg listV gvalid by (rule FG)
interpretation VL: VListBijective pg gvalid cleaned_listV
  by (rule FG.finite_graph_vlist_bijective)

lemma isabelle_body_vertex_count:
  assumes H: "gvalid (graph_in_state st)" and RUN: "Prim_body st r en"
  shows "Zlength (cleaned_listV (graph_in_state en)) =
    Zlength (cleaned_listV (graph_in_state st)) + 1"
proof -
  obtain u v e where U: "vvalid (graph_in_state st) u"
    and V: "\<not> vvalid (graph_in_state st) v"
    and ADD: "addEdge pg pg (graph_in_state st) (graph_in_state en) u v e"
    using RUN unfolding Prim_body_def get_min_cut_edge_def add_to_mst_def StateRelMonad.bind_def get_def update_def
    by (auto split: prod.splits; blast)
  have N: "gvalid (graph_in_state en)" by (rule AG.addEdge_gvalid[OF H ADD])
  interpret A: addEdge pg pg "graph_in_state st" "graph_in_state en" u v e by (rule ADD)
  have SET: "set (cleaned_listV (graph_in_state en)) = insert v (set (cleaned_listV (graph_in_state st)))"
    using A.addEdge_vvalid U VL.bijective_vertices[OF H] VL.bijective_vertices[OF N] by auto
  have FRESH: "v \<notin> set (cleaned_listV (graph_in_state st))" using V VL.bijective_vertices[OF H] by blast
  have "length (cleaned_listV (graph_in_state en)) = Suc (length (cleaned_listV (graph_in_state st)))"
    using arg_cong[OF SET, of card] VL.bijective_listV_NoDup[OF H] VL.bijective_listV_NoDup[OF N] FRESH
    by (simp add: distinct_card)
  then show ?thesis by simp
qed

theorem Prim2_correct:
  "Hoare (\<lambda>st. st=initSt) Prim2 (\<lambda>_ st. M.is_mst g (graph_in_state st))"
proof -
  let ?N = "Zlength (cleaned_listV g)"
  let ?P = "\<lambda>i (_::unit) st. isabelle_invariant st \<and> Zlength (cleaned_listV (graph_in_state st)) = i+1"
  have POS: "0 < ?N" using SRC VL.bijective_vertices[OF G] by (cases "cleaned_listV g") auto
  have EMPTY: "set (cleaned_listV empty_graph) = {src}"
    using VL.bijective_vertices[OF EG.empty_graph_valid] EG.empty_graph_vvalid by auto
  have ONE: "Zlength (cleaned_listV empty_graph)=1"
    using arg_cong[OF EMPTY, of card] VL.bijective_listV_NoDup[OF EG.empty_graph_valid] by (simp add: distinct_card)
  have INIT: "?P 0 () initSt" using isabelle_init_invariant ONE by (simp add: initSt_def)
  have BODY: "Hoare (?P i a) Prim_body (?P (i+1))" for i and a :: unit
    unfolding Hoare_def
  proof (intro allI impI)
    fix st r en assume PRE: "?P i a st" and RUN: "Prim_body st r en"
    have INV: "isabelle_invariant st" using PRE by blast
    have NEXT: "isabelle_invariant en" using isabelle_body_invariant INV RUN unfolding Hoare_def by blast
    have H: "gvalid (graph_in_state st)" using INV by blast
    have COUNT: "Zlength (cleaned_listV (graph_in_state en)) = Zlength (cleaned_listV (graph_in_state st))+1"
      by (rule isabelle_body_vertex_count[OF H RUN])
    show "?P (i+1) r en" using NEXT PRE COUNT by auto
  qed
  have LOOP: "Hoare (?P 0 ()) Prim2 (?P (?N-1))"
    unfolding Prim2_def by (rule StateRelHoare.Hoare_range_iter') (use POS BODY in auto)
  have FINISH: "M.is_mst g (graph_in_state st)" if P: "?P (?N-1) r st" for r st
  proof -
    have H: "gvalid (graph_in_state st)" and TREE: "tree (graph_in_state st)"
      and EX: "\<exists>y. M.is_mst g y \<and> subgraph2 pg pg (graph_in_state st) y" using P by blast+
    obtain y where MY: "M.is_mst g y" and SUB: "subgraph2 pg pg (graph_in_state st) y" using EX by blast
    interpret S: subgraph2 pg pg "graph_in_state st" y by (rule SUB)
    have YG: "subgraph_vertex_eq pg pg y g" using M.is_mst_legal[OF MY] by blast
    interpret YG: subgraph_vertex_eq pg pg y g by (rule YG)
    have SUBSET: "set (cleaned_listV (graph_in_state st)) \<subseteq> set (cleaned_listV g)"
      using S.subgraph2_vertex YG.subgraph_vertex VL.bijective_vertices[OF H] VL.bijective_vertices[OF G] by blast
    have COUNT: "card (set (cleaned_listV (graph_in_state st))) = card (set (cleaned_listV g))"
      using P VL.bijective_listV_NoDup[OF H] VL.bijective_listV_NoDup[OF G] by (simp add: distinct_card)
    have SAME: "set (cleaned_listV (graph_in_state st)) = set (cleaned_listV g)"
      by (rule card_subset_eq[OF finite_set SUBSET COUNT])
    have VEQ: "subgraph_vertex_eq pg pg (graph_in_state st) g"
    proof
      fix v show "vvalid (graph_in_state st) v \<longleftrightarrow> vvalid g v"
        using SAME VL.bijective_vertices[OF H] VL.bijective_vertices[OF G] by blast
    next
      fix x z e assume E: "step_aux (graph_in_state st) e x z"
      show "step_aux g e x z" by (rule YG.subgraph_step_aux[OF S.subgraph2_step_aux[OF E]])
    qed
    show ?thesis by (rule isabelle_spanning_subtree_mst[OF SV NE SU UG EL TR H TREE VEQ MY SUB])
  qed
  show ?thesis
  proof (rule StateRelHoare.Hoare_conseq)
    show "\<And>st. st=initSt \<Longrightarrow> ?P 0 () st" using INIT by simp
    show "\<And>r st. ?P (?N-1) r st \<Longrightarrow> M.is_mst g (graph_in_state st)" by (rule FINISH)
    show "Hoare (?P 0 ()) Prim2 (?P (?N-1))" by (rule LOOP)
  qed
qed

end

end

end
