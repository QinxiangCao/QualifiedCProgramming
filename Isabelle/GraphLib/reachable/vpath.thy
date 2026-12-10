theory vpath
  imports path reachable_basic Graph_Walks "ListLib.NoDup"
begin

context Path_Operations
begin
definition valid_vpath :: "'g \<Rightarrow> 'v \<Rightarrow> 'v list \<Rightarrow> 'v \<Rightarrow> bool" where
  "valid_vpath g u p v \<longleftrightarrow> (\<exists>q. path_valid g q \<and> vertex_in_path q = p \<and> head q = u \<and> tail q = v)"
end

context Path
begin
lemma valid_vpath_not_nil: "valid_vpath g u p v \<Longrightarrow> p \<noteq> []"
  unfolding valid_vpath_def using path_valid_vertex_not_nil by blast
end

context EmptyPath
begin
lemma valid_vpath_empty: "valid_vpath g v [v] v"
  unfolding valid_vpath_def
  by (intro exI[where x="empty_path v"])
    (simp add: empty_path_valid empty_path_vertex isabelle_empty_head isabelle_empty_tail)
end

context Path
begin
lemma valid_vpath_empty_inv: "valid_vpath g u [x] v \<Longrightarrow> u = x \<and> v = x"
proof -
  assume V: "valid_vpath g u [x] v"
  obtain q where Q: "path_valid g q" "vertex_in_path q = [x]" "head q = u" "tail q = v"
    using V unfolding valid_vpath_def by blast
  have U: "u = x" using head_valid[OF Q(1)] Q by simp
  have W: "v = x" using tail_valid[OF Q(1)] Q by (simp add: tl_error_def)
  show ?thesis using U W by blast
qed
end

context SinglePath
begin
lemma single_vpath_valid:
  assumes S: "step g u v"
  shows "valid_vpath g u [u,v] v"
proof -
  obtain e where E: "step_aux g e u v" using S unfolding step_def by blast
  show ?thesis unfolding valid_vpath_def
    by (intro exI[where x="single_path u v e"])
      (simp add: single_path_valid[OF E] single_path_vertex isabelle_single_head[OF E] isabelle_single_tail[OF E])
qed
end

context Path
begin
lemma valid_vpath_single_inv:
  assumes V: "valid_vpath g u [x,y] v"
  shows "u = x \<and> v = y \<and> step g x y"
proof -
  obtain q where Q: "path_valid g q" "vertex_in_path q = [x,y]" "head q = u" "tail q = v"
    using V unfolding valid_vpath_def by blast
  have U: "u = x" using head_valid[OF Q(1)] Q by simp
  have W: "v = y" using tail_valid[OF Q(1)] Q by (simp add: tl_error_def)
  have C: "vpath_iff_epath_prop g [x,y] (edge_in_path q)"
    using vpath_iff_epath[OF Q(1)] Q(2) by simp
  have L: "length (edge_in_path q) = 1" using C unfolding vpath_iff_epath_prop_def by auto
  obtain e where E: "edge_in_path q = [e]"
    using L by (cases "edge_in_path q") (auto simp: length_Suc_conv)
  have "step_aux g e x y" using C E unfolding vpath_iff_epath_prop_def by simp
  then show ?thesis using U W unfolding step_def by blast
qed
end

context ConcatPath
begin
lemma valid_vpath_app:
  assumes A: "valid_vpath g u p1 v" and B: "valid_vpath g v p2 w"
  shows "valid_vpath g u (p1 @ tl p2) w"
proof -
  obtain a where VA: "path_valid g a" "vertex_in_path a = p1" "head a = u" "tail a = v"
    using A unfolding valid_vpath_def by blast
  obtain b where VB: "path_valid g b" "vertex_in_path b = p2" "head b = v" "tail b = w"
    using B unfolding valid_vpath_def by blast
  have C: "tail a = head b" using VA VB by simp
  show ?thesis unfolding valid_vpath_def
    by (intro exI[where x="concat_path a b"])
      (use VA VB concat_path_valid[OF VA(1) VB(1) C]
        path_concat_head_elim[OF VA(1) VB(1) C] path_concat_tail_elim[OF VA(1) VB(1) C]
        in \<open>auto simp: concat_path_vertex\<close>)
qed
end

context Destruct1nPath
begin

lemma valid_vpath_inv_1n:
  assumes V: "valid_vpath g u p v"
  shows "(u = v \<and> p = [u]) \<or> (\<exists>w p'. p = u # p' \<and> step g u w \<and> valid_vpath g w p' v)"
proof -
  obtain a where A: "path_valid g a" "vertex_in_path a = p" "head a = u" "tail a = v"
    using V unfolding valid_vpath_def by blast
  have D: "path_cons_spec g a (destruct_1n_path g a)" by (rule destruct_1n_spec[OF A(1)])
  show ?thesis
  proof (cases "destruct_1n_path g a")
    case (DestructBase1n w)
    have E: "a = empty_path w" using D DestructBase1n by (simp add: path_cons_spec_def)
    show ?thesis using A E by (auto simp: empty_path_vertex isabelle_empty_head isabelle_empty_tail)
  next
    case (DestructStep1n b x y e)
    have VB: "path_valid g b" and HB: "head b = y" and S: "step_aux g e x y"
      and E: "a = concat_path (single_path x y e) b"
      using D DestructStep1n by (auto simp: path_cons_spec_def)
    have VS: "path_valid g (single_path x y e)" by (rule single_path_valid[OF S])
    have C: "tail (single_path x y e) = head b" using isabelle_single_tail[OF S] HB by simp
    have X: "x = u" using A(3) E path_concat_head_elim[OF VS VB C] isabelle_single_head[OF S] by simp
    have T: "tail b = v" using A(4) E path_concat_tail_elim[OF VS VB C] by simp
    obtain xs where B: "vertex_in_path b = y # xs" using head_valid[OF VB] HB
      by (cases "vertex_in_path b") auto
    have P: "p = u # vertex_in_path b" using A(2) E X B
      by (simp add: concat_path_vertex single_path_vertex)
    have R: "valid_vpath g y (vertex_in_path b) v"
      unfolding valid_vpath_def using VB HB T by blast
    show ?thesis using P R step_trivial[OF S] X by blast
  qed
qed

lemma valid_vpath_cons_inv:
  "valid_vpath g u (u # p) v \<Longrightarrow> (p = [] \<and> u = v) \<or> (\<exists>w. step g u w \<and> valid_vpath g w p v)"
  using valid_vpath_inv_1n by fastforce

lemma valid_vpath_start: "valid_vpath g u p v \<Longrightarrow> \<exists>p'. p = u # p'"
  using valid_vpath_inv_1n by blast

lemma valid_vpath_cons:
  assumes S: "step g u v" and V: "valid_vpath g v p w"
  shows "valid_vpath g u (u # p) w"
proof -
  obtain ps where P: "p = v # ps" using valid_vpath_start[OF V] by blast
  show ?thesis using valid_vpath_app[OF single_vpath_valid[OF S] V] P by simp
qed

lemma isabelle_vpath_to_walk:
  assumes V: "valid_vpath g u p v"
  shows "vertex_walk (step g) u p v"
  using V
proof (induction p arbitrary: u v rule: length_induct)
  case (1 p)
  show ?case using valid_vpath_inv_1n[OF "1.prems"]
  proof
    assume "u = v \<and> p = [u]"
    then show ?thesis by simp
  next
    assume "\<exists>w ps. p = u # ps \<and> step g u w \<and> valid_vpath g w ps v"
    then obtain w ps where P: "p = u # ps" and S: "step g u w" and W: "valid_vpath g w ps v" by blast
    have R: "vertex_walk (step g) w ps v" by (rule "1.IH"[rule_format, OF _ W]) (simp add: P)
    have "vertex_walk (step g) u (u # ps) v"
      by (rule vertex_walk_cons[of "step g" u w ps v, OF S R])
    then show ?thesis using P by simp
  qed
qed

lemma isabelle_walk_to_vpath:
  "vertex_walk (step g) u p v \<Longrightarrow> valid_vpath g u p v"
  by (induction "step g" u p v rule: vertex_walk.induct)
    (auto intro: valid_vpath_empty valid_vpath_cons)

lemma isabelle_vpath_walk_iff:
  "valid_vpath g u p v \<longleftrightarrow> vertex_walk (step g) u p v"
  using isabelle_vpath_to_walk isabelle_walk_to_vpath by blast

lemma valid_vpath_app_inv:
  "valid_vpath g u (p1 @ v # p2) w \<Longrightarrow>
    valid_vpath g u (p1 @ [v]) v \<and> valid_vpath g v (v # p2) w"
  unfolding isabelle_vpath_walk_iff by (rule vertex_walk_split[THEN iffD1])

theorem valid_vpath_ind_1n:
  assumes B: "\<And>v. Q v [v] v"
    and S: "\<And>u v p w. step g u v \<Longrightarrow> valid_vpath g v p w \<Longrightarrow>
      Q v p w \<Longrightarrow> Q u (u # p) w"
    and V: "valid_vpath g u p v"
  shows "Q u p v"
  using V
proof (induction p arbitrary: u v rule: length_induct)
  case (1 p)
  show ?case using valid_vpath_inv_1n[OF "1.prems"]
  proof
    assume "u = v \<and> p = [u]"
    then show ?thesis using B by simp
  next
    assume "\<exists>w ps. p = u # ps \<and> step g u w \<and> valid_vpath g w ps v"
    then obtain w ps where P: "p = u # ps" and E: "step g u w" and W: "valid_vpath g w ps v" by blast
    have Q: "Q w ps v" by (rule "1.IH"[rule_format, OF _ W]) (simp add: P)
    show ?thesis using S[OF E W Q] P by simp
  qed
qed

theorem valid_vpath_ind_n1:
  assumes B: "\<And>v. Q v [v] v"
    and S: "\<And>u p v w. valid_vpath g u p v \<Longrightarrow> Q u p v \<Longrightarrow>
      step g v w \<Longrightarrow> Q u (p @ [w]) w"
    and V: "valid_vpath g u p v"
  shows "Q u p v"
  using V
proof (induction p arbitrary: u v rule: rev_induct)
  case Nil then show ?case using valid_vpath_not_nil by blast
next
  case (snoc a p)
  have W: "vertex_walk (step g) u (p @ [a]) v" using snoc.prems isabelle_vpath_to_walk by blast
  have VA: "v = a" using vertex_walk_ends[OF W] by simp
  show ?case
  proof (cases "p = []")
    case True
    have H: "valid_vpath g u [a] v" using snoc.prems True by simp
    have U: "u = a" and V: "v = a" using valid_vpath_empty_inv[OF H] by auto
    show ?thesis using B[of a] U V True by simp
  next
    case False
    have P: "p = butlast p @ [last p]" using False by simp
    have W': "vertex_walk (step g) u (butlast p @ [last p,a]) a"
      using W VA P by (metis append_assoc append_Cons append_Nil)
    have R: "valid_vpath g u p (last p)" and E: "step g (last p) a"
      using vertex_walk_snoc_inv[OF W'] P isabelle_walk_to_vpath by auto
    show ?thesis using S[OF R snoc.IH[OF R] E] VA by simp
  qed
qed

lemma valid_vpath_inv_n1:
  "valid_vpath g u p v \<Longrightarrow> (u = v \<and> p = [u]) \<or>
    (\<exists>ps w. p = ps @ [v] \<and> valid_vpath g u ps w \<and> step g w v)"
  by (rule valid_vpath_ind_n1) auto

lemma valid_vpath_end: "valid_vpath g u p v \<Longrightarrow> \<exists>ps. p = ps @ [v]"
  using valid_vpath_inv_n1 by blast

lemma valid_vpath_snoc:
  "valid_vpath g u p v \<Longrightarrow> step g v w \<Longrightarrow> valid_vpath g u (p @ [w]) w"
  using vertex_walk_snoc by (simp add: isabelle_vpath_walk_iff)

lemma valid_vpath_snoc_inv:
  "valid_vpath g u (p @ [z,v]) v \<Longrightarrow> valid_vpath g u (p @ [z]) z \<and> step g z v"
  using vertex_walk_snoc_inv by (simp add: isabelle_vpath_walk_iff)

lemma valid_vpath_reachable: "valid_vpath g u p v \<Longrightarrow> reachable g u v"
  unfolding reachable_def isabelle_vpath_walk_iff by (rule vertex_walk_reachable)

lemma reachable_valid_vpath:
  "reachable g u v \<Longrightarrow> \<exists>p. valid_vpath g u p v"
  unfolding reachable_def
  by (induction rule: rtranclp_induct) (auto intro: valid_vpath_empty valid_vpath_snoc)

end

context Path_Operations
begin
definition is_simple_vpath :: "'g \<Rightarrow> 'v \<Rightarrow> 'v list \<Rightarrow> 'v \<Rightarrow> bool" where
  "is_simple_vpath g u p v \<longleftrightarrow> valid_vpath g u p v \<and> distinct p"
end

context Destruct1nPath
begin
lemma valid_vpath_remove_cycle:
  assumes V: "valid_vpath g u (l1 @ x # l2 @ x # l3) v"
  shows "valid_vpath g u (l1 @ x # l3) v"
proof -
  have A: "valid_vpath g u (l1 @ [x]) x"
    using valid_vpath_app_inv[OF V] by blast
  have B: "valid_vpath g x (x # l3) v"
    using valid_vpath_app_inv[of g u "l1 @ x # l2" x l3 v] V
    by (simp add: append_assoc)
  show ?thesis using valid_vpath_app[OF A B] by simp
qed

theorem valid_vpath_simple:
  assumes V: "valid_vpath g u p v"
  shows "\<exists>q. is_simple_vpath g u q v"
  using V
proof (induction p rule: length_induct)
  case (1 p)
  show ?case
  proof (cases "distinct p")
    case True then show ?thesis using "1.prems" unfolding is_simple_vpath_def by blast
  next
    case False
    then obtain x l1 l2 l3 where P: "p = l1 @ x # l2 @ x # l3"
      using Nodup_exists_repetition by blast
    have W: "valid_vpath g u (l1 @ x # l3) v"
      by (rule valid_vpath_remove_cycle) (use "1.prems" P in blast)
    have L: "length (l1 @ x # l3) < length p" by (simp add: P)
    show ?thesis by (rule "1.IH"[rule_format, OF L W])
  qed
qed
end

context Path_Operations
begin
definition is_vpath_through_exactly_vset ::
  "'g \<Rightarrow> 'v \<Rightarrow> 'v list \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> bool" where
  "is_vpath_through_exactly_vset g u p v V \<longleftrightarrow> valid_vpath g u p v \<and>
    (\<forall>x. V x \<longleftrightarrow> (\<exists>p1 p2. valid_vpath g u (u # p1 @ [x]) x \<and>
      valid_vpath g x (x # p2 @ [v]) v \<and> (u # p1) @ x # (p2 @ [v]) = p))"
end

context Destruct1nPath
begin
theorem is_vpath_through_exactly_vset_correct:
  assumes V: "valid_vpath g u p v"
  shows "is_vpath_through_exactly_vset g u p v (\<lambda>x. x \<in> set (butlast (tl p)))"
proof -
  have C: "\<And>x. x \<in> set (butlast (tl p)) \<longleftrightarrow>
    (\<exists>p1 p2. valid_vpath g u (u # p1 @ [x]) x \<and>
      valid_vpath g x (x # p2 @ [v]) v \<and> (u # p1) @ x # (p2 @ [v]) = p)"
  proof
    fix x assume X: "x \<in> set (butlast (tl p))"
    obtain ps where P: "p = u # ps" using valid_vpath_start[OF V] by blast
    have N: "ps \<noteq> []" using X P by auto
    have L: "last p = v" using vertex_walk_ends[OF isabelle_vpath_to_walk[OF V]] by blast
    have LV: "last ps = v" using L P N by simp
    have PV: "ps = butlast ps @ [v]" using append_butlast_last_id[OF N] LV by simp
    obtain a b where AB: "butlast ps = a @ x # b" using X P by (auto dest: split_list)
    have E: "p = (u # a) @ x # (b @ [v])" by (subst P, subst PV, subst AB) simp
    have A: "valid_vpath g u (u # a @ [x]) x" and B: "valid_vpath g x (x # b @ [v]) v"
      using valid_vpath_app_inv[of g u "u # a" x "b @ [v]" v] V E by auto
    show "\<exists>p1 p2. valid_vpath g u (u # p1 @ [x]) x \<and>
      valid_vpath g x (x # p2 @ [v]) v \<and> (u # p1) @ x # (p2 @ [v]) = p"
      using A B E by blast
  next
    fix x assume "\<exists>p1 p2. valid_vpath g u (u # p1 @ [x]) x \<and>
      valid_vpath g x (x # p2 @ [v]) v \<and> (u # p1) @ x # (p2 @ [v]) = p"
    then obtain a b where "p = (u # a) @ x # (b @ [v])" by blast
    then show "x \<in> set (butlast (tl p))" by (simp add: butlast_append)
  qed
  show ?thesis using V C unfolding is_vpath_through_exactly_vset_def by blast
qed
end

end
