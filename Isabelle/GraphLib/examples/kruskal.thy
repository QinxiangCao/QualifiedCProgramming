theory kruskal
  imports prim
begin

context Destruct1nPath
begin

lemma addEdge0_epath_new_to_old:
  "addEdge pg pg g h u v e \<Longrightarrow> valid_epath h x p y \<Longrightarrow> e \<notin> set p \<Longrightarrow> valid_epath g x p y"
  by (rule addEdge2_valid_epath_new_to_old)

context
  fixes gvalid :: "'g \<Rightarrow> bool" and tree :: "'g \<Rightarrow> bool"
    and bijective_listE :: "'g \<Rightarrow> 'e list" and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option" and r :: 'g
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and EL: "EListBijective pg gvalid bijective_listE"
    and AE: "addEdgeInSubgraph pg gvalid" and TR: "Tree pg pd tree" and R: "gvalid r"
begin
interpretation SV: StepValid pg by fact
interpretation SU: StepUniqueUndirected pg gvalid by fact
interpretation UG: UndirectedGraph pg by fact
interpretation EL: EListBijective pg gvalid bijective_listE by fact
interpretation AE: addEdgeInSubgraph pg gvalid by fact
interpretation T: Tree pg pd tree by fact
interpretation W: TotalWeight_Operations bijective_listE weight .
interpretation M: MST_Operations pg gvalid bijective_listE weight tree .

theorem kruskal_step:
  assumes STATE: "gvalid g1 \<and> (\<forall>u. \<not> (\<exists>p. is_simple_epath g1 u p u \<and> p \<noteq> [])) \<and>
      (\<exists>y1. M.is_mst r y1 \<and> subgraph2 pg pg g1 y1)"
    and E: "step_aux r e u v" and ADD: "addEdge pg pg g1 g2 u v e"
    and MIN: "min_object_of_subset Z_op_le (\<lambda>a. evalid r a \<and>
      (\<forall>x y. step_aux r a x y \<longrightarrow> \<not> reachable g1 x y)) (weight r) e"
  shows "(\<forall>u. \<not> (\<exists>p. is_simple_epath g2 u p u \<and> p \<noteq> [])) \<and>
    (\<exists>y2. M.is_mst r y2 \<and> subgraph2 pg pg g2 y2)"
proof -
  obtain y1 where MST: "M.is_mst r y1" and SUB: "subgraph2 pg pg g1 y1" using STATE by blast
  interpret SUB: subgraph2 pg pg g1 y1 by fact
  interpret ADD: addEdge pg pg g1 g2 u v e by fact
  have Y: "gvalid y1" and TY: "tree y1" and SR: "subgraph_vertex_eq pg pg y1 r"
    using M.is_mst_legal[OF MST] by auto
  interpret SR: subgraph_vertex_eq pg pg y1 r by fact
  have UY: "vvalid y1 u" and VY: "vvalid y1 v"
    using SR.subgraph_vertex SV.step_vvalid1[OF E] SV.step_vvalid2[OF E] by blast+
  have SAFE: "\<And>x y. step_aux r e x y \<Longrightarrow> \<not> reachable g1 x y"
    using MIN unfolding MaxMin.min_object_of_subset_def by blast
  have NUV: "\<not> reachable g1 u v" by (rule SAFE[OF E])
  have EXT: "\<exists>y2. M.is_mst r y2 \<and> subgraph2 pg pg g2 y2"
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
    have SYR: "subgraph2 pg pg y1 r" by unfold_locales
      (use SR.subgraph_vertex SR.subgraph_step_aux in \<open>blast+\<close>)
    obtain h where H: "gvalid h" and ADD1: "addEdge pg pg y1 h u v e" and HR: "subgraph2 pg pg h r"
      using AE.add_original_edge_in_subgraph[OF R Y SYR E UY VY NY] by blast
    interpret ADD1: addEdge pg pg y1 h u v e by fact
    interpret HR: subgraph2 pg pg h r by fact
    obtain p where P: "is_simple_epath h u p u" and EP: "e \<in> set p"
      using tree_addEdge_have_circuit[OF SV SU TR Y TY UY VY NY ADD1] by blast
    have EH: "step_aux h e u v" by (rule addEdge2_new_step_uv[OF ADD1])
    have CU: "reachable g1 u u" by (simp add: reachable_def)
    obtain x y a where X: "reachable g1 u x" and YOUT: "\<not> reachable g1 u y"
      and A: "step_aux h a x y" and AP: "a \<in> set p" and ANE: "a \<noteq> e"
      using isabelle_cycle_cross_edge[where Cut="reachable g1 u", OF SU UG H CU NUV EH EP P] by blast
    have NXY: "\<not> reachable g1 x y"
    proof
      assume XY: "reachable g1 x y"
      have "reachable g1 u y" by (rule reachable_trans[OF X XY])
      then show False using YOUT by blast
    qed
    have NYX: "\<not> reachable g1 y x"
    proof
      assume YX: "reachable g1 y x"
      have "reachable g1 x y" by (rule UG.reachable_sym[OF SU YX])
      then show False using NXY by blast
    qed
    have AY: "step_aux y1 a x y" by (rule addEdge2_keep_step[OF ADD1 A ANE])
    have AR: "step_aux r a x y" by (rule SR.subgraph_step_aux[OF AY])
    have SAFEA: "\<And>s t. step_aux r a s t \<Longrightarrow> \<not> reachable g1 s t"
      using SU.step_aux_unique_undirected[OF R _ AR] NXY NYX by blast
    have EA: "evalid r a" by (rule SV.step_evalid[OF AR])
    have WE: "Z_op_le (weight r e) (weight r a)" using MIN EA SAFEA
      unfolding MaxMin.min_object_of_subset_def by blast
    obtain i where I: "gvalid i" and ADD2: "addEdge pg pg i h x y a"
      and IR: "subgraph2 pg pg i r" and IX: "vvalid i x" and IY: "vvalid i y" and NA: "\<not> evalid i a"
      using AE.remove_edge_in_subgraph[OF R H HR SV.step_vvalid1[OF A] SV.step_vvalid2[OF A] SV.step_evalid[OF A] A] by blast
    interpret ADD2: addEdge pg pg i h x y a by fact
    interpret IR: subgraph2 pg pg i r by fact
    have UV: "vvalid y1 u \<and> vvalid y1 v \<and> \<not> evalid y1 e" using UY VY NY by blast
    have TI: "tree i" by (rule addEdge2_delete_circuit_tree[OF SV SU UG TR Y H TY UV ADD1 NA ADD2 P EP AP ANE])
    have VH: "\<And>z. vvalid h z \<longleftrightarrow> vvalid y1 z" by (rule addEdge2_vvalid_iff[OF ADD1 UY VY])
    have VI: "\<And>z. vvalid h z \<longleftrightarrow> vvalid i z" by (rule addEdge2_vvalid_iff[OF ADD2 IX IY])
    have SI: "subgraph_vertex_eq pg pg i r"
    proof
      fix z show "vvalid i z \<longleftrightarrow> vvalid r z" using VI[of z] VH[of z] SR.subgraph_vertex[of z] by blast
    next
      fix z w b assume B: "step_aux i b z w"
      show "step_aux r b z w" by (rule IR.subgraph2_step_aux[OF B])
    qed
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
        have SR: "step_aux r a z w" by (rule SR.subgraph_step_aux[OF SY])
        have NR: "\<not> reachable g1 z w" by (rule SAFEA[OF SR])
        have "reachable g1 z w" by (rule step_trivial[THEN step_rt, OF S])
        then show False using NR by blast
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
  obtain y2 where M2: "M.is_mst r y2" and S2: "subgraph2 pg pg g2 y2" using EXT by blast
  interpret S2: subgraph2 pg pg g2 y2 by fact
  have T2: "tree y2" using M.is_mst_legal[OF M2] by blast
  have LIFT: "\<And>x p y. valid_epath g2 x p y \<Longrightarrow> valid_epath y2 x p y"
  proof -
    fix x p y assume P: "valid_epath g2 x p y"
    show "valid_epath y2 x p y" using P unfolding isabelle_epath_walk_iff
      by (induction p arbitrary: x) (auto intro: S2.subgraph2_step_aux)
  qed
  have ACYCLIC: "\<forall>u. \<not> (\<exists>p. is_simple_epath g2 u p u \<and> p \<noteq> [])"
  proof (intro allI notI)
    fix z assume "\<exists>p. is_simple_epath g2 z p z \<and> p \<noteq> []"
    then obtain p where Q: "is_simple_epath g2 z p z" and N: "p \<noteq> []" by blast
    have VQ: "valid_epath g2 z p z" and DQ: "distinct p" using Q unfolding is_simple_epath_def by auto
    have "is_simple_epath y2 z p z" using LIFT[OF VQ] DQ by (simp add: is_simple_epath_def)
    then show False using T.tree_no_curcuit[OF T2] N by blast
  qed
  show ?thesis using ACYCLIC M2 S2 by blast
qed
end

end
end
