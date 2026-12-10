theory prim
  imports Graph_MST_Weight_Facts
begin

context Destruct1nPath
begin

lemma tree_addEdge_have_circuit:
  assumes SV: "StepValid pg" and SU: "StepUniqueUndirected pg gvalid" and TR: "Tree pg pd tree"
    and I: "gvalid i" and TI: "tree i" and U: "vvalid i u" and V: "vvalid i v"
    and N: "\<not> evalid i e" and ADD: "addEdge pg pg i h u v e"
  shows "\<exists>p. is_simple_epath h u p u \<and> e \<in> set p \<and> p \<noteq> []"
proof -
  interpret T: Tree pg pd tree by fact
  have R: "reachable i u v" using T.tree_connected[OF TI] U V unfolding connected_def by blast
  obtain p where P: "valid_epath i u p v" using reachable_valid_epath[OF R] by blast
  obtain q where Q: "is_simple_epath i u q v" using valid_epath_simple_directed[OF SU I P] by blast
  have VQ: "valid_epath i u q v" and DQ: "distinct q" using Q unfolding is_simple_epath_def by auto
  have NQ: "e \<notin> set q" by (rule addEdge2_edge_not_in_old_path[OF SV N VQ])
  have VH: "valid_epath h u q v" by (rule addEdge2_valid_epath[OF ADD VQ])
  have E: "step_aux h e v u" by (rule addEdge2_new_step_vu[OF ADD])
  have LOOP: "valid_epath h u (q @ [e]) u" by (rule valid_epath_snoc[OF VH E])
  show ?thesis by (intro exI[where x="q @ [e]"])
    (use LOOP DQ NQ in \<open>auto simp: is_simple_epath_def\<close>)
qed

lemma addEdge2_replace_edge_connected:
  assumes SU: "StepUniqueUndirected pg gvalid" and UG: "UndirectedGraph pg" and TR: "Tree pg pd tree"
    and Y: "gvalid y1" and H: "gvalid h" and TY: "tree y1"
    and U: "vvalid y1 u" and V: "vvalid y1 v" and ADD1: "addEdge pg pg y1 h u v e"
    and N: "\<not> evalid i a" and ADD2: "addEdge pg pg i h x y a"
    and P: "is_simple_epath h u p u" and IN: "a \<in> set p"
  shows "connected i"
proof -
  interpret T: Tree pg pd tree by fact
  interpret ADD1: addEdge pg pg y1 h u v e by fact
  have STEP: "step y1 \<le> step h" using ADD1.addEdge_step_aux unfolding step_def by blast
  have REACH: "\<And>x y. reachable y1 x y \<Longrightarrow> reachable h x y"
    unfolding reachable_def by (rule rtranclp_mono[THEN predicate2D, OF STEP])
  have SAME: "\<And>x. vvalid h x \<longleftrightarrow> vvalid y1 x" using U V ADD1.addEdge_vvalid by blast
  have HC: "connected h" unfolding connected_def
  proof (intro allI impI)
    fix s t assume S: "vvalid h s" and TT: "vvalid h t"
    have "reachable y1 s t" using T.tree_connected[OF TY] S TT SAME unfolding connected_def by blast
    then show "reachable h s t" by (rule REACH)
  qed
  show ?thesis by (rule isabelle_cycle_delete_connected[OF SU UG H ADD2 N P IN HC])
qed

context
  fixes gvalid :: "'g \<Rightarrow> bool" and tree :: "'g \<Rightarrow> bool"
  assumes SV: "StepValid pg" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and TR: "Tree pg pd tree"
begin
interpretation T: Tree pg pd tree by fact

lemma addEdge2_delete_circuit_no_circuit:
  assumes Y: "gvalid y1" and H: "gvalid h" and TY: "tree y1" and NE: "\<not> evalid y1 e"
    and ADD1: "addEdge pg pg y1 h u v e" and NA: "\<not> evalid i a" and ADD2: "addEdge pg pg i h x y a"
    and P: "is_simple_epath h u p u" and EP: "e \<in> set p" and AP: "a \<in> set p" and AE: "a \<noteq> e"
  shows "\<not> (\<exists>z q. q \<noteq> [] \<and> is_simple_epath i z q z)"
proof
  assume "\<exists>z q. q \<noteq> [] \<and> is_simple_epath i z q z"
  then obtain z q where NQ: "q \<noteq> []" and Q: "is_simple_epath i z q z" by blast
  have VQ: "valid_epath i z q z" and DQ: "distinct q" using Q unfolding is_simple_epath_def by auto
  have VH: "valid_epath h z q z" by (rule addEdge2_valid_epath[OF ADD2 VQ])
  have QH: "is_simple_epath h z q z" using VH DQ by (simp add: is_simple_epath_def)
  show False
  proof (cases "e \<in> set q")
    case True
    obtain po where PO: "is_simple_epath y1 u po v" and PM: "\<forall>b. b \<in> set po \<longleftrightarrow> b \<in> set p \<and> b \<noteq> e"
      using addEdge2_cycle_without_new_edge_simple[OF SU UG H NE ADD1 P EP] by blast
    obtain qo where QO: "is_simple_epath y1 u qo v" and QM: "\<forall>b. b \<in> set qo \<longleftrightarrow> b \<in> set q \<and> b \<noteq> e"
      using addEdge2_cycle_without_new_edge_simple[OF SU UG H NE ADD1 QH True] by blast
    have EQ: "po = qo" by (rule tree_one_simple_epath[OF TR SU UG Y TY PO QO])
    have IN: "a \<in> set po" using PM AP AE by blast
    have OUT: "a \<notin> set q" by (rule addEdge2_edge_not_in_old_path[OF SV NA VQ])
    show False using IN OUT EQ QM by blast
  next
    case False
    have VY: "valid_epath y1 z q z" by (rule addEdge2_valid_epath_new_to_old[OF ADD1 VH False])
    have "is_simple_epath y1 z q z" using VY DQ by (simp add: is_simple_epath_def)
    then show False using T.tree_no_curcuit[OF TY] NQ by blast
  qed
qed

lemma addEdge2_delete_circuit_tree:
  assumes Y: "gvalid y1" and H: "gvalid h" and TY: "tree y1"
    and UV: "vvalid y1 u \<and> vvalid y1 v \<and> \<not> evalid y1 e"
    and ADD1: "addEdge pg pg y1 h u v e" and NA: "\<not> evalid i a" and ADD2: "addEdge pg pg i h x y a"
    and P: "is_simple_epath h u p u" and EP: "e \<in> set p" and AP: "a \<in> set p" and AE: "a \<noteq> e"
  shows "tree i"
proof (rule T.tree_decide)
  have U: "vvalid y1 u" and V: "vvalid y1 v" and NE: "\<not> evalid y1 e" using UV by auto
  show "connected i" by (rule addEdge2_replace_edge_connected[OF SU UG TR Y H TY U V ADD1 NA ADD2 P AP])
  show "\<not> (\<exists>z q. q \<noteq> [] \<and> is_simple_epath i z q z)"
    by (rule addEdge2_delete_circuit_no_circuit[OF Y H TY NE ADD1 NA ADD2 P EP AP AE])
qed
end

lemma circuit_have_pair_cross_edge:
  assumes SU: "StepUniqueUndirected pg gvalid" and UG: "UndirectedGraph pg" and H: "gvalid h"
    and U: "vvalid i u" and V: "\<not> vvalid i v" and E: "step_aux h e u v"
    and IN: "e \<in> set p" and P: "is_simple_epath h u p u"
  shows "\<exists>x y a. vvalid i x \<and> \<not> vvalid i y \<and> step_aux h a x y \<and> a \<in> set p \<and> a \<noteq> e"
proof -
  interpret SU: StepUniqueUndirected pg gvalid by fact
  obtain l1 l2 where EQ: "p = l1 @ e # l2" using IN by (auto dest: split_list)
  have VP: "valid_epath h u (l1 @ e # l2) u" and DP: "distinct (l1 @ e # l2)"
    using P EQ unfolding is_simple_epath_def by auto
  obtain z where PRE: "valid_epath h u l1 z" and R: "valid_epath h z (e # l2) u"
    using valid_epath_app_inv[OF VP] by blast
  obtain w where EW: "step_aux h e z w" and POST: "valid_epath h w l2 u"
    using valid_epath_cons_inv[OF R] by blast
  have C: "(u = z \<and> v = w) \<or> (u = w \<and> z = v)"
    by (rule SU.step_aux_unique_undirected[OF H E EW])
  have N1: "e \<notin> set l1" and N2: "e \<notin> set l2" using DP by auto
  show ?thesis
  proof (cases "z = u \<and> w = v")
    case True
    have PV: "valid_epath h v l2 u" using POST True by simp
    have REV: "valid_epath h u (rev l2) v" by (rule valid_epath_rev[OF UG PV])
    obtain x y a where X: "vvalid i x" and Y: "\<not> vvalid i y" and A: "step_aux h a x y" and L: "a \<in> set (rev l2)"
      using valid_epath_cross[where P="vvalid i", OF U V REV] by blast
    show ?thesis using X Y A L EQ N2 by auto
  next
    case False
    then have ZV: "z = v" using C by blast
    have PV: "valid_epath h u l1 v" using PRE ZV by simp
    obtain x y a where X: "vvalid i x" and Y: "\<not> vvalid i y" and A: "step_aux h a x y" and L: "a \<in> set l1"
      using valid_epath_cross[where P="vvalid i", OF U V PV] by blast
    show ?thesis using X Y A L EQ N1 by auto
  qed
qed

context
  fixes gvalid :: "'g \<Rightarrow> bool" and tree :: "'g \<Rightarrow> bool"
    and bijective_listE :: "'g \<Rightarrow> 'e list" and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option" and r :: 'g
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and EL: "EListBijective pg gvalid bijective_listE"
    and AE: "addEdgeExist pg gvalid" and TR: "Tree pg pd tree" and R: "gvalid r"
begin
interpretation SV: StepValid pg by fact
interpretation SU: StepUniqueUndirected pg gvalid by fact
interpretation UG: UndirectedGraph pg by fact
interpretation EL: EListBijective pg gvalid bijective_listE by fact
interpretation AE: addEdgeExist pg gvalid by fact
interpretation T: Tree pg pd tree by fact
interpretation W: TotalWeight_Operations bijective_listE weight .
interpretation M: MST_Operations pg gvalid bijective_listE weight tree .

theorem prim_step:
  assumes STATE: "gvalid g1 \<and> tree g1 \<and> (\<exists>y1. M.is_mst r y1 \<and> subgraph2 pg pg g1 y1)"
    and E: "step_aux r e u v" and U: "vvalid g1 u" and V: "\<not> vvalid g1 v"
    and ADD: "addEdge pg pg g1 g2 u v e"
    and MIN: "min_object_of_subset Z_op_le
      (\<lambda>a. \<exists>x y. vvalid g1 x \<and> \<not> vvalid g1 y \<and> step_aux r a x y) (weight r) e"
  shows "\<exists>y2. M.is_mst r y2 \<and> subgraph2 pg pg g2 y2"
proof -
  obtain y1 where MST: "M.is_mst r y1" and SUB: "subgraph2 pg pg g1 y1" using STATE by blast
  interpret SUB: subgraph2 pg pg g1 y1 by fact
  have Y: "gvalid y1" and TY: "tree y1" and SR: "subgraph_vertex_eq pg pg y1 r"
    using M.is_mst_legal[OF MST] by auto
  interpret SR: subgraph_vertex_eq pg pg y1 r by fact
  interpret ADD: addEdge pg pg g1 g2 u v e by fact
  have UY: "vvalid y1 u" by (rule SUB.subgraph2_vertex[OF U])
  have VR: "vvalid r v" by (rule SV.step_vvalid2[OF E])
  have VY: "vvalid y1 v" using SR.subgraph_vertex VR by blast
  show ?thesis
  proof (cases "evalid y1 e")
    case True
    have EY: "step_aux y1 e u v" by (rule M.mst_edge_step[OF NE SU UG R MST True E])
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
    obtain h where H: "gvalid h" and ADD1: "addEdge pg pg y1 h u v e"
      using AE.addEdge_valid[OF Y UY VY NY] by blast
    interpret ADD1: addEdge pg pg y1 h u v e by fact
    obtain p where P: "is_simple_epath h u p u" and EP: "e \<in> set p"
      using tree_addEdge_have_circuit[OF SV SU TR Y TY UY VY NY ADD1] by blast
    have EH: "step_aux h e u v" by (rule addEdge2_new_step_uv[OF ADD1])
    obtain x y a where X: "vvalid g1 x" and YOUT: "\<not> vvalid g1 y" and A: "step_aux h a x y"
      and AP: "a \<in> set p" and ANE: "a \<noteq> e"
      using circuit_have_pair_cross_edge[OF SU UG H U V EH EP P] by blast
    obtain i where I: "gvalid i" and ADD2: "addEdge pg pg i h x y a"
      and IX: "vvalid i x" and IY: "vvalid i y" and NA: "\<not> evalid i a"
      using AE.addEdge_valid_inv[OF H SV.step_vvalid1[OF A] SV.step_vvalid2[OF A] SV.step_evalid[OF A] A] by blast
    interpret ADD2: addEdge pg pg i h x y a by fact
    have UV: "vvalid y1 u \<and> vvalid y1 v \<and> \<not> evalid y1 e" using UY VY NY by blast
    have TI: "tree i" by (rule addEdge2_delete_circuit_tree[OF SV SU UG TR Y H TY UV ADD1 NA ADD2 P EP AP ANE])
    have VH: "\<And>z. vvalid h z \<longleftrightarrow> vvalid y1 z" by (rule addEdge2_vvalid_iff[OF ADD1 UY VY])
    have VI: "\<And>z. vvalid h z \<longleftrightarrow> vvalid i z" by (rule addEdge2_vvalid_iff[OF ADD2 IX IY])
    have ER: "step_aux r e v u" by (rule UG.step_sym[OF E])
    have SI: "subgraph_vertex_eq pg pg i r"
    proof
      fix z show "vvalid i z \<longleftrightarrow> vvalid r z" using VI[of z] VH[of z] SR.subgraph_vertex[of z] by blast
    next
      fix z w b assume B: "step_aux i b z w"
      have BH: "step_aux h b z w" by (rule addEdge2_old_step[OF ADD2 B])
      have "step_aux y1 b z w \<or> (b = e \<and> ((z = u \<and> w = v) \<or> (z = v \<and> w = u)))"
        using BH ADD1.addEdge_step_aux by blast
      then show "step_aux r b z w" using SR.subgraph_step_aux E ER by blast
    qed
    have AY: "step_aux y1 a x y" by (rule addEdge2_keep_step[OF ADD1 A ANE])
    have AR: "step_aux r a x y" by (rule SR.subgraph_step_aux[OF AY])
    have WE: "Z_op_le (weight r e) (weight r a)" using MIN X YOUT AR
      unfolding MaxMin.min_object_of_subset_def by blast
    have H1: "W.total_weight r h = Z_op_plus (weight r e) (W.total_weight r y1)"
      by (rule W.isabelle_total_weight_addEdge[OF EL Y H NY ADD1])
    have H2: "W.total_weight r h = Z_op_plus (weight r a) (W.total_weight r i)"
      by (rule W.isabelle_total_weight_addEdge[OF EL I H NA ADD2])
    have SUM: "Z_op_plus (weight r e) (W.total_weight r y1) = Z_op_plus (weight r a) (W.total_weight r i)"
      using H1 H2 by metis
    have INAY: "a \<in> set (bijective_listE y1)" using EL.bijective_edges[OF Y] SV.step_evalid[OF AY] by blast
    have LE: "Z_op_le (W.total_weight r i) (W.total_weight r y1)"
    proof (rule isabelle_option_weight_exchange[OF WE SUM])
      assume N: "weight r a = None"
      show "W.total_weight r y1 = None" by (rule W.isabelle_total_weight_none[OF INAY N])
    qed
    have MY: "\<And>b. gvalid b \<and> tree b \<and> subgraph_vertex_eq pg pg b r \<Longrightarrow>
      Z_op_le (W.total_weight r y1) (W.total_weight r b)"
      using MST unfolding M.is_mst_def MaxMin.min_object_of_subset_def by blast
    have MI: "M.is_mst r i" unfolding M.is_mst_def MaxMin.min_object_of_subset_def
    proof (rule conjI)
      show "gvalid i \<and> tree i \<and> subgraph_vertex_eq pg pg i r" using I TI SI by blast
    next
      show "\<forall>b. gvalid b \<and> tree b \<and> subgraph_vertex_eq pg pg b r \<longrightarrow>
        Z_op_le (W.total_weight r i) (W.total_weight r b)"
      proof (intro allI impI)
        fix b assume B: "gvalid b \<and> tree b \<and> subgraph_vertex_eq pg pg b r"
        show "Z_op_le (W.total_weight r i) (W.total_weight r b)" by (rule Z_op_le_trans[OF LE MY[OF B]])
      qed
    qed
    have NOA: "\<And>z w. \<not> step_aux g1 a z w"
    proof -
      fix z w show "\<not> step_aux g1 a z w"
      proof
        assume S: "step_aux g1 a z w"
        have SY: "step_aux y1 a z w" by (rule SUB.subgraph2_step_aux[OF S])
        have RR: "step_aux r a z w" by (rule SR.subgraph_step_aux[OF SY])
        show False using SU.step_aux_unique_undirected[OF R RR AR] SV.step_vvalid1[OF S] SV.step_vvalid2[OF S] YOUT by blast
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
end
