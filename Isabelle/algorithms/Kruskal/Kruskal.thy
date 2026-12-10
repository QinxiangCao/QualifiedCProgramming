theory Kruskal
  imports Prim "GraphLib.kruskal"
begin

locale initialForest = Graph pg + GValid gvalid
  for pg :: "('g,'v,'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" +
  fixes initial_forest :: "'g \<Rightarrow> 'g"
  assumes initial_forest_valid: "gvalid g \<Longrightarrow> gvalid (initial_forest g)"
    and initial_forest_vvalid: "\<And>g v. vvalid (initial_forest g) v \<longleftrightarrow> vvalid g v"
    and initial_forest_evalid: "\<And>g e. evalid (initial_forest g) e \<longleftrightarrow> False"

record 'g St =
  graph_in_state :: 'g

locale Kruskal_Operations = Graph pg + EdgeWeight weight
  for pg :: "('g,'v,'e) graph_data" and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option" +
  fixes g :: 'g and initial_forest :: "'g \<Rightarrow> 'g"
begin

definition initSt :: "'g St" where
  "initSt = \<lparr>graph_in_state=initial_forest g\<rparr>"

definition add_to_mst :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> ('g St,unit) program" where
  "add_to_mst u v e = update (\<lambda>s1 s2. addEdge pg pg (graph_in_state s1) (graph_in_state s2) u v e)"

definition selectable_edge :: "'g St \<Rightarrow> 'e \<Rightarrow> bool" where
  "selectable_edge s e \<longleftrightarrow> evalid g e \<and>
    (\<forall>u v. step_aux g e u v \<longrightarrow> \<not> reachable (graph_in_state s) u v)"

definition get_min_edge :: "('g St \<Rightarrow> 'e \<Rightarrow> bool) \<Rightarrow> ('g St,'e) program" where
  "get_min_edge f = get (\<lambda>s e. min_object_of_subset Z_op_le (f s) (weight g) e)"

definition Kruskal :: "('g St,unit) program" where
  "Kruskal = whileP (\<lambda>s. \<exists>e. selectable_edge s e)
    (StateRelMonad.bind (get_min_edge selectable_edge) (\<lambda>e.
      StateRelMonad.bind (get (\<lambda>s (u,v). step_aux g e u v)) (\<lambda>x.
        add_to_mst (fst x) (snd x) e)))"

end

locale Kruskal_Context = Kruskal_Operations pg weight g initial_forest +
  Destruct1nPath pg pd empty_path single_path concat_path destruct_1n_path
  for pg :: "('g,'v,'e) graph_data" and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option"
    and g :: 'g and initial_forest :: "'g \<Rightarrow> 'g"
    and pd :: "('g,'v,'e,'p) path_data" and empty_path :: "'v \<Rightarrow> 'p"
    and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p" and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and destruct_1n_path :: "'g \<Rightarrow> 'p \<Rightarrow> ('p,'e,'v) PathConsView" +
  fixes gvalid :: "'g \<Rightarrow> bool" and tree :: "'g \<Rightarrow> bool" and bijective_listE :: "'g \<Rightarrow> 'e list"
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and EL: "EListBijective pg gvalid bijective_listE" and TR: "Tree pg pd tree"
    and G: "gvalid g" and C: "connected g"
    and AS: "addEdgeInSubgraph pg gvalid" and AG: "addEdgeGValid pg gvalid"
    and IF: "initialForest pg gvalid initial_forest"
begin
interpretation SV: StepValid pg by (rule SV)
interpretation NE: NoEmptyEdge pg gvalid by (rule NE)
interpretation SU: StepUniqueUndirected pg gvalid by (rule SU)
interpretation UG: UndirectedGraph pg by (rule UG)
interpretation T: Tree pg pd tree by (rule TR)
interpretation AG: addEdgeGValid pg gvalid by (rule AG)
interpretation IF: initialForest pg gvalid initial_forest by (rule IF)
interpretation M: MST_Operations pg gvalid bijective_listE weight tree .

abbreviation isabelle_invariant where
  "isabelle_invariant st \<equiv> (\<forall>u. \<not> (\<exists>p. is_simple_epath (graph_in_state st) u p u \<and> p\<noteq>[])) \<and>
    (\<exists>y. M.is_mst g y \<and> subgraph2 pg pg (graph_in_state st) y) \<and>
    gvalid (graph_in_state st) \<and> subgraph_vertex_eq pg pg (graph_in_state st) g"

lemma isabelle_init_invariant: "isabelle_invariant initSt"
proof -
  obtain y where MY: "M.is_mst g y"
    using connected_have_mst_in_subgraph[OF SV NE SU UG EL TR G C AS] by blast
  have YG: "subgraph_vertex_eq pg pg y g" using M.is_mst_legal[OF MY] by blast
  interpret YG: subgraph_vertex_eq pg pg y g by (rule YG)
  have VOID: "\<not> step_aux (initial_forest g) e u v" for e u v
    using SV.step_evalid IF.initial_forest_evalid by blast
  have SUB: "subgraph2 pg pg (initial_forest g) y"
    by unfold_locales (use IF.initial_forest_vvalid YG.subgraph_vertex VOID in blast)+
  have SAME: "subgraph_vertex_eq pg pg (initial_forest g) g"
    by unfold_locales (use IF.initial_forest_vvalid VOID in blast)+
  have ACYCLIC: "\<not> (\<exists>p. is_simple_epath (initial_forest g) u p u \<and> p\<noteq>[])" for u
  proof
    assume "\<exists>p. is_simple_epath (initial_forest g) u p u \<and> p\<noteq>[]"
    then obtain e es where P: "valid_epath (initial_forest g) u (e#es) u"
      unfolding is_simple_epath_def by (metis list.exhaust)
    show False using valid_epath_cons_inv[OF P] VOID by blast
  qed
  show ?thesis using ACYCLIC MY SUB SAME IF.initial_forest_valid[OF G] by (auto simp: initSt_def)
qed

lemma isabelle_body_invariant:
  "Hoare isabelle_invariant
    (StateRelMonad.bind (get_min_edge selectable_edge) (\<lambda>e.
      StateRelMonad.bind (get (\<lambda>s (u,v). step_aux g e u v)) (\<lambda>x.
        add_to_mst (fst x) (snd x) e))) (\<lambda>_. isabelle_invariant)"
proof -
  have STEP: "isabelle_invariant en"
    if I: "isabelle_invariant st" and E: "step_aux g e u v"
      and MIN: "min_object_of_subset Z_op_le (selectable_edge st) (weight g) e"
      and ADD: "addEdge pg pg (graph_in_state st) (graph_in_state en) u v e" for st en u v e
  proof -
    have H: "gvalid (graph_in_state st)" and SAME: "subgraph_vertex_eq pg pg (graph_in_state st) g" using I by blast+
    interpret SAME: subgraph_vertex_eq pg pg "graph_in_state st" g by (rule SAME)
    interpret A: addEdge pg pg "graph_in_state st" "graph_in_state en" u v e by (rule ADD)
    have UV: "vvalid (graph_in_state st) u" "vvalid (graph_in_state st) v"
      using SAME.subgraph_vertex SV.step_vvalid1[OF E] SV.step_vvalid2[OF E] by blast+
    have NEW: "(\<forall>x. \<not> (\<exists>p. is_simple_epath (graph_in_state en) x p x \<and> p\<noteq>[])) \<and>
      (\<exists>y. M.is_mst g y \<and> subgraph2 pg pg (graph_in_state en) y)"
      apply (rule kruskal_step[OF SV NE SU UG EL AS TR G _ E ADD])
       using I apply blast
      using MIN apply (simp add: selectable_edge_def[abs_def])
      done
    have NV: "gvalid (graph_in_state en)" by (rule AG.addEdge_gvalid[OF H ADD])
    have NS: "subgraph_vertex_eq pg pg (graph_in_state en) g"
    proof
      fix z show "vvalid (graph_in_state en) z \<longleftrightarrow> vvalid g z"
        using A.addEdge_vvalid UV SAME.subgraph_vertex by blast
    next
      fix x z a assume S: "step_aux (graph_in_state en) a x z"
      show "step_aux g a x z" using S A.addEdge_step_aux SAME.subgraph_step_aux E UG.step_sym[OF E] by blast
    qed
    show ?thesis using NEW NV NS by blast
  qed
  show ?thesis using STEP unfolding Hoare_def get_min_edge_def add_to_mst_def StateRelMonad.bind_def get_def update_def
    by (auto split: prod.splits; blast)
qed

lemma isabelle_invariant_no_selection:
  assumes I: "isabelle_invariant st" and STOP: "\<not>(\<exists>e. selectable_edge st e)"
  shows "M.is_mst g (graph_in_state st)"
proof -
  have H: "gvalid (graph_in_state st)" and SAME: "subgraph_vertex_eq pg pg (graph_in_state st) g"
    and AC: "\<forall>u. \<not>(\<exists>p. is_simple_epath (graph_in_state st) u p u \<and> p\<noteq>[])"
    and EX: "\<exists>y. M.is_mst g y \<and> subgraph2 pg pg (graph_in_state st) y" using I by blast+
  interpret SAME: subgraph_vertex_eq pg pg "graph_in_state st" g by (rule SAME)
  have EDGE: "step_aux g e x z \<Longrightarrow> reachable (graph_in_state st) x z" for e x z
  proof -
    assume E: "step_aux g e x z"
    have EV: "evalid g e" by (rule SV.step_evalid[OF E])
    obtain a b where AB: "step_aux g e a b" and R: "reachable (graph_in_state st) a b"
      using STOP EV unfolding selectable_edge_def by blast
    have "(x=a \<and> z=b) \<or> (x=b \<and> a=z)" by (rule SU.step_aux_unique_undirected[OF G E AB])
    then show ?thesis using R UG.reachable_sym[OF SU R] by blast
  qed
  have MONO: "step g \<le> reachable (graph_in_state st)" using EDGE unfolding step_def by blast
  have TRANSFER: "reachable g x z \<Longrightarrow> reachable (graph_in_state st) x z" for x z
  proof -
    assume R: "reachable g x z"
    show ?thesis using R unfolding reachable_def
      by (induction rule: rtranclp_induct)
        (auto intro: rtranclp_trans dest: MONO[THEN predicate2D, unfolded reachable_def])
  qed
  have CON: "connected (graph_in_state st)"
    using C SAME.subgraph_vertex TRANSFER unfolding connected_def by blast
  have TREE: "tree (graph_in_state st)" by (rule T.tree_decide[OF CON]) (use AC in blast)
  obtain y where MY: "M.is_mst g y" and SUB: "subgraph2 pg pg (graph_in_state st) y" using EX by blast
  show ?thesis by (rule isabelle_spanning_subtree_mst[OF SV NE SU UG EL TR H TREE SAME MY SUB])
qed

theorem Kruskal_correct:
  "Hoare (\<lambda>st. st=initSt) Kruskal (\<lambda>_ st. M.is_mst g (graph_in_state st))"
proof -
  have LOOP: "Hoare isabelle_invariant Kruskal (\<lambda>_ st. isabelle_invariant st \<and> \<not>(\<exists>e. selectable_edge st e))"
    unfolding Kruskal_def
    apply (rule StateRelHoare.Hoare_whileP)
    using isabelle_body_invariant unfolding Hoare_def by blast
  show ?thesis
  proof (rule StateRelHoare.Hoare_conseq)
    show "\<And>st. st=initSt \<Longrightarrow> isabelle_invariant st" using isabelle_init_invariant by simp
    show "\<And>r st. isabelle_invariant st \<and> \<not>(\<exists>e. selectable_edge st e) \<Longrightarrow> M.is_mst g (graph_in_state st)"
      using isabelle_invariant_no_selection by blast
    show "Hoare isabelle_invariant Kruskal (\<lambda>_ st. isabelle_invariant st \<and> \<not>(\<exists>e. selectable_edge st e))" by (rule LOOP)
  qed
qed

end

end
