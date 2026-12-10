theory epath
  imports path reachable_restricted Zweight Graph_Walks "ListLib.NoDup"
begin

context Path_Operations
begin
definition valid_epath :: "'g \<Rightarrow> 'v \<Rightarrow> 'e list \<Rightarrow> 'v \<Rightarrow> bool" where
  "valid_epath g u p v \<longleftrightarrow> (\<exists>q. path_valid g q \<and> edge_in_path q = p \<and> head q = u \<and> tail q = v)"
end

context EmptyPath
begin
lemma valid_epath_empty: "valid_epath g v [] v"
  unfolding valid_epath_def
  by (intro exI[where x="empty_path v"])
    (simp add: empty_path_valid empty_path_edge isabelle_empty_head isabelle_empty_tail)
end

context Path
begin
lemma valid_epath_nil_inv:
  assumes V: "valid_epath g u [] v"
  shows "u = v"
proof -
  obtain q where Q: "path_valid g q" "edge_in_path q = []" "head q = u" "tail q = v"
    using V unfolding valid_epath_def by blast
  have L: "length (vertex_in_path q) = 1"
    using vpath_iff_epath[OF Q(1)] Q(2) unfolding vpath_iff_epath_prop_def by simp
  obtain a where A: "vertex_in_path q = [a]"
    using L by (cases "vertex_in_path q") (auto simp: length_Suc_conv)
  show ?thesis using head_valid[OF Q(1)] tail_valid[OF Q(1)] Q A by (auto simp: tl_error_def)
qed
end

context SinglePath
begin
lemma valid_epath_single:
  assumes S: "step_aux g e u v"
  shows "valid_epath g u [e] v"
  unfolding valid_epath_def
  by (intro exI[where x="single_path u v e"])
    (simp add: single_path_valid[OF S] single_path_edge isabelle_single_head[OF S] isabelle_single_tail[OF S])
end

context Path
begin
lemma valid_epath_single_inv:
  assumes V: "valid_epath g u [e] v"
  shows "step_aux g e u v"
proof -
  obtain q where Q: "path_valid g q" "edge_in_path q = [e]" "head q = u" "tail q = v"
    using V unfolding valid_epath_def by blast
  have C: "vpath_iff_epath_prop g (vertex_in_path q) [e]"
    using vpath_iff_epath[OF Q(1)] Q(2) by simp
  have L: "length (vertex_in_path q) = 2" using C unfolding vpath_iff_epath_prop_def by simp
  obtain a b where AB: "vertex_in_path q = [a,b]"
    using L by (cases "vertex_in_path q"; cases "tl (vertex_in_path q)") auto
  have U: "u = a" using head_valid[OF Q(1)] Q AB by simp
  have W: "v = b" using tail_valid[OF Q(1)] Q AB by (simp add: tl_error_def)
  show ?thesis using C AB U W unfolding vpath_iff_epath_prop_def by simp
qed
end

context ConcatPath
begin
lemma valid_epath_app:
  assumes A: "valid_epath g u p1 v" and B: "valid_epath g v p2 w"
  shows "valid_epath g u (p1 @ p2) w"
proof -
  obtain a where VA: "path_valid g a" "edge_in_path a = p1" "head a = u" "tail a = v"
    using A unfolding valid_epath_def by blast
  obtain b where VB: "path_valid g b" "edge_in_path b = p2" "head b = v" "tail b = w"
    using B unfolding valid_epath_def by blast
  have C: "tail a = head b" using VA VB by simp
  show ?thesis unfolding valid_epath_def
    by (intro exI[where x="concat_path a b"])
      (use VA VB concat_path_valid[OF VA(1) VB(1) C]
        path_concat_head_elim[OF VA(1) VB(1) C] path_concat_tail_elim[OF VA(1) VB(1) C]
        in \<open>auto simp: concat_path_edge\<close>)
qed
end

context Destruct1nPath
begin

lemma valid_epath_cons_inv:
  assumes V: "valid_epath g u (e # es) w"
  shows "\<exists>v. step_aux g e u v \<and> valid_epath g v es w"
proof -
  obtain a where A: "path_valid g a" "edge_in_path a = e # es" "head a = u" "tail a = w"
    using V unfolding valid_epath_def by blast
  have D: "path_cons_spec g a (destruct_1n_path g a)" by (rule destruct_1n_spec[OF A(1)])
  show ?thesis
  proof (cases "destruct_1n_path g a")
    case (DestructBase1n x)
    then have "a = empty_path x" using D by (simp add: path_cons_spec_def)
    then show ?thesis using A(2) by (simp add: empty_path_edge)
  next
    case (DestructStep1n b x y f)
    have VB: "path_valid g b" and HB: "head b = y" and S: "step_aux g f x y"
      and E: "a = concat_path (single_path x y f) b"
      using D DestructStep1n by (auto simp: path_cons_spec_def)
    have VS: "path_valid g (single_path x y f)" by (rule single_path_valid[OF S])
    have C: "tail (single_path x y f) = head b" using isabelle_single_tail[OF S] HB by simp
    have X: "x = u" using A(3) E path_concat_head_elim[OF VS VB C] isabelle_single_head[OF S] by simp
    have T: "tail b = w" using A(4) E path_concat_tail_elim[OF VS VB C] by simp
    have EF: "f = e" and ES: "edge_in_path b = es"
      using A(2) E by (auto simp: concat_path_edge single_path_edge)
    have "valid_epath g y es w" unfolding valid_epath_def using VB HB T ES by blast
    then show ?thesis using S X EF by blast
  qed
qed

lemma valid_epath_app_inv:
  "valid_epath g u (p1 @ p2) w \<Longrightarrow> \<exists>v. valid_epath g u p1 v \<and> valid_epath g v p2 w"
proof (induction p1 arbitrary: u)
  case Nil then show ?case by (auto intro: valid_epath_empty)
next
  case (Cons e es)
  have V: "valid_epath g u (e # (es @ p2)) w" using Cons.prems by simp
  obtain x where E: "step_aux g e u x" and V: "valid_epath g x (es @ p2) w"
    using valid_epath_cons_inv[OF V] by blast
  obtain y where A: "valid_epath g x es y" and B: "valid_epath g y p2 w" using Cons.IH[OF V] by blast
  have "valid_epath g u (e # es) y" using valid_epath_app[OF valid_epath_single[OF E] A] by simp
  then show ?case using B by blast
qed
end

context PathComposition
begin
lemma valid_epath_cons:
  "step_aux g e u v \<Longrightarrow> valid_epath g v p w \<Longrightarrow> valid_epath g u (e # p) w"
  using valid_epath_app[of g u "[e]" v p w] valid_epath_single by fastforce

lemma valid_epath_snoc:
  "valid_epath g u p v \<Longrightarrow> step_aux g e v w \<Longrightarrow> valid_epath g u (p @ [e]) w"
  using valid_epath_app valid_epath_single by blast
end

context Destruct1nPath
begin
lemma valid_epath_snoc_inv:
  "valid_epath g u (p @ [e]) w \<Longrightarrow> \<exists>v. valid_epath g u p v \<and> step_aux g e v w"
  using valid_epath_app_inv valid_epath_single_inv by blast

lemma valid_epath_ind_1n:
  assumes B: "\<And>v. X v [] v"
    and S: "\<And>u v e p w. step_aux g e u v \<Longrightarrow> valid_epath g v p w \<Longrightarrow> X v p w \<Longrightarrow> X u (e # p) w"
    and V: "valid_epath g u p v"
  shows "X u p v"
  using V
proof (induction p arbitrary: u v)
  case Nil then show ?case using valid_epath_nil_inv B by blast
next
  case (Cons e es)
  then obtain w where E: "step_aux g e u w" and W: "valid_epath g w es v"
    using valid_epath_cons_inv by blast
  show ?case by (rule S[OF E W Cons.IH[OF W]])
qed

lemma valid_epath_ind_n1:
  assumes B: "\<And>v. X v [] v"
    and S: "\<And>u p v w e. valid_epath g u p v \<Longrightarrow> X u p v \<Longrightarrow> step_aux g e v w \<Longrightarrow> X u (p @ [e]) w"
    and V: "valid_epath g u p v"
  shows "X u p v"
  using V
proof (induction p arbitrary: u v rule: rev_induct)
  case Nil then show ?case using valid_epath_nil_inv B by blast
next
  case (snoc e es)
  then obtain w where W: "valid_epath g u es w" and E: "step_aux g e w v"
    using valid_epath_snoc_inv by blast
  show ?case by (rule S[OF W snoc.IH[OF W] E])
qed

lemma isabelle_epath_walk_iff:
  "valid_epath g u p v \<longleftrightarrow> edge_walk (step_aux g) u p v"
proof
  assume V: "valid_epath g u p v"
  show "edge_walk (step_aux g) u p v" by (rule valid_epath_ind_1n[OF _ _ V]) auto
next
  assume "edge_walk (step_aux g) u p v"
  then show "valid_epath g u p v"
    by (induction p arbitrary: u) (auto intro: valid_epath_empty valid_epath_cons)
qed

lemma valid_epath_inv_n1:
  "valid_epath g u p v \<Longrightarrow> (u = v \<and> p = []) \<or>
    (\<exists>p' w e. p = p' @ [e] \<and> valid_epath g u p' w \<and> step_aux g e w v)"
  by (cases p rule: rev_cases) (auto dest: valid_epath_nil_inv valid_epath_snoc_inv)

lemma valid_epath_inv_1n:
  "valid_epath g u p v \<Longrightarrow> (u = v \<and> p = []) \<or>
    (\<exists>e w p'. p = e # p' \<and> step_aux g e u w \<and> valid_epath g w p' v)"
  by (cases p) (auto dest: valid_epath_nil_inv valid_epath_cons_inv)

lemma valid_epath_reachable: "valid_epath g u p v \<Longrightarrow> reachable g u v"
  unfolding isabelle_epath_walk_iff reachable_def step_def
  by (rule edge_walk_reachable)

lemma valid_epath_reachable_without:
  assumes V: "valid_epath g u p v" and E: "e \<notin> set p"
  shows "reachable_without g e u v"
  using V E
proof (induction p arbitrary: u)
  case Nil then show ?case using valid_epath_nil_inv unfolding reachable_without_def by auto
next
  case (Cons a p)
  obtain w where S: "step_aux g a u w" and W: "valid_epath g w p v"
    using valid_epath_cons_inv[OF Cons.prems(1)] by blast
  have R: "reachable_without g e w v" by (rule Cons.IH[OF W]) (use Cons.prems in auto)
  have T: "step_without g e u w" using S Cons.prems(2) unfolding step_without_def by auto
  show ?case using T R unfolding reachable_without_def by (rule converse_rtranclp_into_rtranclp)
qed
end

context PathConstruction
begin
lemma reachable_valid_epath:
  "reachable g u v \<Longrightarrow> \<exists>p. valid_epath g u p v"
  unfolding reachable_def
proof (induction rule: rtranclp_induct)
  case base then show ?case by (auto intro: valid_epath_empty)
next
  case (step y z)
  then obtain p e where P: "valid_epath g u p y" and E: "step_aux g e y z"
    unfolding step_def by blast
  show ?case using valid_epath_snoc[OF P E] by blast
qed

lemma reachable_without_valid_epath:
  "reachable_without g e u v \<Longrightarrow> \<exists>p. valid_epath g u p v \<and> e \<notin> set p"
  unfolding reachable_without_def
proof (induction rule: rtranclp_induct)
  case base then show ?case by (auto intro: valid_epath_empty)
next
  case (step y z)
  then obtain p a where P: "valid_epath g u p y" and E: "e \<notin> set p" "step_aux g a y z" "e \<noteq> a"
    unfolding step_without_def by blast
  show ?case using valid_epath_snoc[OF P E(2)] E by auto
qed
end

context Destruct1nPath
begin
theorem valid_epath_rev:
  assumes U: "UndirectedGraph pg" and V: "valid_epath g u p v"
  shows "valid_epath g v (rev p) u"
proof -
  interpret U: UndirectedGraph pg by fact
  show ?thesis using V edge_walk_rev[of "step_aux g" u p v]
    by (auto simp: isabelle_epath_walk_iff intro: U.step_sym)
qed

theorem valid_epath_cross:
  assumes U: "P u" and V: "\<not> P v" and W: "valid_epath g u p v"
  shows "\<exists>x y a. P x \<and> \<not> P y \<and> step_aux g a x y \<and> a \<in> set p"
  using W U V
proof (induction p arbitrary: u)
  case Nil then show ?case using valid_epath_nil_inv by blast
next
  case (Cons a p)
  obtain w where S: "step_aux g a u w" and R: "valid_epath g w p v"
    using valid_epath_cons_inv[OF Cons.prems(1)] by blast
  show ?case
  proof (cases "P w")
    case True then show ?thesis using Cons.IH[OF R True Cons.prems(3)] by auto
  next
    case False then show ?thesis using S Cons.prems(2) by auto
  qed
qed
end

context Path_Operations
begin
definition is_simple_epath :: "'g \<Rightarrow> 'v \<Rightarrow> 'e list \<Rightarrow> 'v \<Rightarrow> bool" where
  "is_simple_epath g u p v \<longleftrightarrow> valid_epath g u p v \<and> distinct p"
end

context Destruct1nPath
begin
context
  fixes g :: 'g
  assumes U: "\<And>e x1 y1 x2 y2. step_aux g e x1 y1 \<Longrightarrow> step_aux g e x2 y2 \<Longrightarrow>
    (x1 = x2 \<and> y1 = y2) \<or> (x1 = y2 \<and> x2 = y1)"
begin
lemma valid_epath_shorten_cycle:
  assumes V: "valid_epath g u (l1 @ e # l2 @ e # l3) v"
  shows "\<exists>q. valid_epath g u q v \<and> length q < length (l1 @ e # l2 @ e # l3) \<and>
    (\<forall>x. x \<in> set q \<longrightarrow> x \<in> set (l1 @ e # l2 @ e # l3))"
proof -
  obtain a where A: "valid_epath g u l1 a" and R1: "valid_epath g a (e # l2 @ e # l3) v"
    using valid_epath_app_inv[OF V] by blast
  obtain b where E1: "step_aux g e a b" and R2: "valid_epath g b (l2 @ e # l3) v"
    using valid_epath_cons_inv[OF R1] by blast
  obtain c where R3: "valid_epath g c (e # l3) v" using valid_epath_app_inv[OF R2] by blast
  obtain d where E2: "step_aux g e c d" and D: "valid_epath g d l3 v"
    using valid_epath_cons_inv[OF R3] by blast
  show ?thesis
  proof (cases "a = c \<and> b = d")
    case True
    have W: "valid_epath g u (l1 @ e # l3) v"
      using valid_epath_app[OF A valid_epath_cons[OF E1]] D True by blast
    show ?thesis by (intro exI[where x="l1 @ e # l3"]) (use W in auto)
  next
    case False
    then have "a = d" using U[OF E1 E2] by blast
    then have W: "valid_epath g u (l1 @ l3) v" using valid_epath_app[OF A] D by blast
    show ?thesis by (intro exI[where x="l1 @ l3"]) (use W in auto)
  qed
qed

theorem valid_epath_simple:
  assumes V: "valid_epath g u p v"
  shows "\<exists>q. is_simple_epath g u q v"
  using V
proof (induction p rule: length_induct)
  case (1 p)
  show ?case
  proof (cases "distinct p")
    case True then show ?thesis using "1.prems" unfolding is_simple_epath_def by blast
  next
    case False
    then obtain e l1 l2 l3 where P: "p = l1 @ e # l2 @ e # l3"
      using Nodup_exists_repetition by blast
    obtain q where W: "valid_epath g u q v" and L: "length q < length p"
      using valid_epath_shorten_cycle[of u l1 e l2 l3 v] "1.prems" P by blast
    show ?thesis by (rule "1.IH"[rule_format, OF L W])
  qed
qed
end

theorem valid_epath_simple_directed:
  assumes U: "StepUniqueUndirected pg gvalid" and G: "gvalid g" and V: "valid_epath g u p v"
  shows "\<exists>q. is_simple_epath g u q v"
proof -
  interpret U: StepUniqueUndirected pg gvalid by fact
  show ?thesis by (rule valid_epath_simple[OF _ V]) (rule U.step_aux_unique_undirected[OF G])
qed

lemma valid_epath_simple_Forall:
  assumes U: "\<And>e x1 y1 x2 y2. step_aux g e x1 y1 \<Longrightarrow> step_aux g e x2 y2 \<Longrightarrow>
      (x1 = x2 \<and> y1 = y2) \<or> (x1 = y2 \<and> x2 = y1)"
    and V: "valid_epath g u p v" and F: "list_all eset p"
  shows "\<exists>q. is_simple_epath g u q v \<and> list_all eset q"
  using V F
proof (induction p rule: length_induct)
  case (1 p)
  show ?case
  proof (cases "distinct p")
    case True then show ?thesis using "1.prems" unfolding is_simple_epath_def by blast
  next
    case False
    then obtain e l1 l2 l3 where P: "p = l1 @ e # l2 @ e # l3" using Nodup_exists_repetition by blast
    have VP: "valid_epath g u (l1 @ e # l2 @ e # l3) v" using "1.prems" P by blast
    have C: "\<exists>q. valid_epath g u q v \<and> length q < length (l1 @ e # l2 @ e # l3) \<and>
      (\<forall>x. x \<in> set q \<longrightarrow> x \<in> set (l1 @ e # l2 @ e # l3))"
    proof (rule valid_epath_shorten_cycle)
      fix a x1 y1 x2 y2
      assume A: "step_aux g a x1 y1" and B: "step_aux g a x2 y2"
      show "(x1 = x2 \<and> y1 = y2) \<or> (x1 = y2 \<and> x2 = y1)" by (rule U[OF A B])
    next
      show "valid_epath g u (l1 @ e # l2 @ e # l3) v" by (rule VP)
    qed
    obtain q where W: "valid_epath g u q v" and L: "length q < length p" and Q: "set q \<subseteq> set p"
      using C P by blast
    have F: "list_all eset q" using Q "1.prems" by (auto simp: list_all_iff)
    show ?thesis by (rule "1.IH"[rule_format, OF L W F])
  qed
qed
end

context Path_Operations
begin
definition is_epath_through_exactly_vset ::
  "'g \<Rightarrow> 'v \<Rightarrow> 'e list \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> bool" where
  "is_epath_through_exactly_vset g u p v V \<longleftrightarrow> valid_epath g u p v \<and>
    (\<forall>x. V x \<longleftrightarrow> (\<exists>p1 p2. p1 \<noteq> [] \<and> p2 \<noteq> [] \<and>
      valid_epath g u p1 x \<and> valid_epath g x p2 v \<and> p1 @ p2 = p))"

definition is_epath_through_vset ::
  "'g \<Rightarrow> 'v \<Rightarrow> 'e list \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> bool" where
  "is_epath_through_vset g u p v S \<longleftrightarrow> valid_epath g u p v \<and>
    (\<forall>p1 p2 x. p1 \<noteq> [] \<longrightarrow> p2 \<noteq> [] \<longrightarrow> p = p1 @ p2 \<longrightarrow> valid_epath g u p1 x \<longrightarrow> S x)"

context includes proper_relation_syntax
begin
lemma is_epath_through_vset_Proper:
  "Proper ((=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r
    Sets.lift_equiv (=) \<Rightarrow>\<^sub>r (=)) is_epath_through_vset"
  unfolding Proper_def respectful_def Sets.lift_equiv_def is_epath_through_vset_def by blast
end
end

context EmptyPath
begin
lemma is_epath_through_vset_nil: "is_epath_through_vset g u [] u S"
  by (simp add: is_epath_through_vset_def valid_epath_empty)
end

context SinglePath
begin
lemma is_epath_through_vset_single:
  assumes E: "step_aux g e u v"
  shows "is_epath_through_vset g u [e] v S"
  unfolding is_epath_through_vset_def
proof (intro conjI allI impI)
  show "valid_epath g u [e] v" by (rule valid_epath_single[OF E])
next
  fix p1 p2 x
  assume A: "p1 \<noteq> []" and B: "p2 \<noteq> []" and C: "[e] = p1 @ p2" and "valid_epath g u p1 x"
  have L: "length p1 + length p2 = 1" using arg_cong[OF C, of length] by simp
  have "0 < length p1" "0 < length p2" using A B by auto
  then show "S x" using L by arith
qed
end

context Path_Operations
begin
lemma is_epath_through_vset_subset:
  "is_epath_through_vset g u p v S1 \<Longrightarrow> (\<And>x. S1 x \<Longrightarrow> S2 x) \<Longrightarrow> is_epath_through_vset g u p v S2"
  unfolding is_epath_through_vset_def by blast
end

context Destruct1nPath
begin
context
  fixes gvalid :: "'g \<Rightarrow> bool" and g :: 'g
  assumes UD: "StepUniqueDirected pg gvalid" and G: "gvalid g"
begin
interpretation UD: StepUniqueDirected pg gvalid by fact

lemma step_aux_unique_end:
  "step_aux g e u v1 \<Longrightarrow> step_aux g e u v2 \<Longrightarrow> v1 = v2"
  using UD.step_aux_unique[OF G] by blast

lemma step_aux_unique_start:
  "step_aux g e u1 v \<Longrightarrow> step_aux g e u2 v \<Longrightarrow> u1 = u2"
  using UD.step_aux_unique[OF G] by blast

theorem valid_epath_unique_end:
  assumes A: "valid_epath g u p v1" and B: "valid_epath g u p v2"
  shows "v1 = v2"
  using A B
proof (induction p arbitrary: u v1 v2)
  case Nil then show ?case using valid_epath_nil_inv by blast
next
  case (Cons e p)
  obtain w1 where E1: "step_aux g e u w1" and P1: "valid_epath g w1 p v1"
    using valid_epath_cons_inv[OF Cons.prems(1)] by blast
  obtain w2 where E2: "step_aux g e u w2" and P2: "valid_epath g w2 p v2"
    using valid_epath_cons_inv[OF Cons.prems(2)] by blast
  have "w1 = w2" by (rule step_aux_unique_end[OF E1 E2])
  then show ?case using Cons.IH[OF P1] P2 by blast
qed

theorem valid_epath_unique_start:
  assumes A: "valid_epath g u1 p v" and B: "valid_epath g u2 p v"
  shows "u1 = u2"
  using A B
proof (induction p arbitrary: u1 u2 v rule: rev_induct)
  case Nil then show ?case using valid_epath_nil_inv by blast
next
  case (snoc e p)
  obtain w1 where P1: "valid_epath g u1 p w1" and E1: "step_aux g e w1 v"
    using valid_epath_snoc_inv[OF snoc.prems(1)] by blast
  obtain w2 where P2: "valid_epath g u2 p w2" and E2: "step_aux g e w2 v"
    using valid_epath_snoc_inv[OF snoc.prems(2)] by blast
  have "w1 = w2" by (rule step_aux_unique_start[OF E1 E2])
  then show ?case using snoc.IH[OF P1] P2 by blast
qed

theorem is_epath_through_vset_app:
  assumes A: "is_epath_through_vset g u p1 m S" and B: "is_epath_through_vset g m p2 v S" and M: "S m"
  shows "is_epath_through_vset g u (p1 @ p2) v S"
proof -
  have PA: "valid_epath g u p1 m" and PB: "valid_epath g m p2 v"
    using A B unfolding is_epath_through_vset_def by blast+
  show ?thesis unfolding is_epath_through_vset_def
  proof (intro conjI allI impI)
    show "valid_epath g u (p1 @ p2) v" by (rule valid_epath_app[OF PA PB])
  next
    fix q1 q2 x
    assume N1: "q1 \<noteq> []" and N2: "q2 \<noteq> []" and EQ: "p1 @ p2 = q1 @ q2"
      and Q: "valid_epath g u q1 x"
    consider (L) n where "q1 = p1 @ n" "p2 = n @ q2"
      | (R) n where "p1 = q1 @ n" "q2 = n @ p2"
      using EQ append_eq_append_conv2[of q1 q2 p1 p2] by metis
    then show "S x"
    proof cases
      case (L n)
      obtain y where Y: "valid_epath g u p1 y" and W: "valid_epath g y n x"
        using valid_epath_app_inv[of g u p1 n x] Q L(1) by blast
      have YM: "y = m" by (rule valid_epath_unique_end[OF Y PA])
      show ?thesis
      proof (cases "n = []")
        case True then show ?thesis using W YM M valid_epath_nil_inv by blast
      next
        case False then show ?thesis using B L(2) W YM N2 unfolding is_epath_through_vset_def by blast
      qed
    next
      case (R n)
      show ?thesis
      proof (cases "n = []")
        case True
        then have "x = m" using valid_epath_unique_end[OF Q] PA R(1) by simp
        then show ?thesis using M by simp
      next
        case False then show ?thesis using A R(1) Q N1 unfolding is_epath_through_vset_def by blast
      qed
    qed
  qed
qed

theorem is_epath_through_vset_union:
  assumes A: "is_epath_through_vset g u p1 m S" and B: "is_epath_through_vset g m p2 v S"
  shows "is_epath_through_vset g u (p1 @ p2) v (\<lambda>x. S x \<or> x = m)"
  by (rule is_epath_through_vset_app)
    (use A B in \<open>auto intro: is_epath_through_vset_subset\<close>)

lemma is_epath_through_vset_cons:
  assumes V: "is_epath_through_vset g w p v S" and W: "S w" and E: "step_aux g e u w"
  shows "is_epath_through_vset g u (e # p) v S"
  using is_epath_through_vset_app[OF is_epath_through_vset_single[OF E] V W] by simp

theorem is_epath_through_vset_split:
  assumes H: "is_epath_through_vset g u p v (\<lambda>x. S x \<or> x = k)"
  shows "is_epath_through_vset g u p v S \<or>
    (\<exists>a b c. is_epath_through_vset g u a k S \<and> is_epath_through_vset g k c v S \<and>
      is_epath_through_vset g k b k (\<lambda>x. S x \<or> x = k) \<and> p = a @ b @ c)"
  using H
proof (induction p arbitrary: u)
  case Nil
  then have "u = v" using valid_epath_nil_inv unfolding is_epath_through_vset_def by blast
  then show ?case using is_epath_through_vset_nil by blast
next
  case (Cons e p)
  have V: "valid_epath g u (e # p) v" using Cons.prems unfolding is_epath_through_vset_def by blast
  obtain w where E: "step_aux g e u w" and W: "valid_epath g w p v"
    using valid_epath_cons_inv[OF V] by blast
  show ?case
  proof (cases "p = []")
    case True
    have "w = v" using W True valid_epath_nil_inv by blast
    then show ?thesis using is_epath_through_vset_single[OF E, of S] True by simp
  next
    case False
    have UW: "S w \<or> w = k" using Cons.prems False valid_epath_single[OF E]
      unfolding is_epath_through_vset_def by (metis append_Cons append_Nil list.distinct(1))
    have T: "is_epath_through_vset g w p v (\<lambda>x. S x \<or> x = k)"
      unfolding is_epath_through_vset_def
    proof (intro conjI allI impI)
      show "valid_epath g w p v" by (rule W)
    next
      fix a b x
      assume A: "a \<noteq> []" and B: "b \<noteq> []" and P: "p = a @ b" and Q: "valid_epath g w a x"
      have Q': "valid_epath g u (e # a) x" by (rule valid_epath_cons[OF E Q])
      show "S x \<or> x = k" using Cons.prems B P Q' unfolding is_epath_through_vset_def
        by (metis append_Cons list.distinct(1))
    qed
    show ?thesis
    proof (cases "is_epath_through_vset g w p v S")
      case True
      show ?thesis
      proof (cases "S w")
        case True
        then show ?thesis using is_epath_through_vset_cons[OF \<open>is_epath_through_vset g w p v S\<close> True E] by blast
      next
        case False
        have WK: "w = k" using UW False by blast
        have A: "is_epath_through_vset g u [e] k S" using is_epath_through_vset_single[OF E, of S] WK by simp
        show ?thesis using A True WK is_epath_through_vset_nil[of g k "\<lambda>x. S x \<or> x = k"]
          by (intro disjI2 exI[where x="[e]"] exI[where x="[]"] exI[where x=p]) auto
      qed
    next
      case False
      obtain a b c where A: "is_epath_through_vset g w a k S" and C: "is_epath_through_vset g k c v S"
        and B: "is_epath_through_vset g k b k (\<lambda>x. S x \<or> x = k)" and P: "p = a @ b @ c"
        using Cons.IH[OF T] False by blast
      show ?thesis
      proof (cases "S w")
        case True
        have A': "is_epath_through_vset g u (e # a) k S" by (rule is_epath_through_vset_cons[OF A True E])
        show ?thesis using A' B C P by (intro disjI2 exI[where x="e # a"] exI[where x=b] exI[where x=c]) auto
      next
        case False
        have WK: "w = k" using UW False by blast
        have A': "is_epath_through_vset g u [e] k S" using is_epath_through_vset_single[OF E, of S] WK by simp
        have AK: "is_epath_through_vset g k a k (\<lambda>x. S x \<or> x = k)"
          using A WK by (auto intro: is_epath_through_vset_subset)
        have B': "is_epath_through_vset g k (a @ b) k (\<lambda>x. S x \<or> x = k)"
          by (rule is_epath_through_vset_app[OF AK B]) simp
        show ?thesis using A' B' C P
          by (intro disjI2 exI[where x="[e]"] exI[where x="a @ b"] exI[where x=c]) (auto simp: append_assoc)
      qed
    qed
  qed
qed

theorem is_epath_through_vset_greedy_cut:
  assumes V: "valid_epath g u p v" and N: "\<not> S v"
  shows "\<exists>x a b. is_epath_through_vset g u a x S \<and> \<not> S x \<and> valid_epath g x b v \<and> p = a @ b"
  using V
proof (induction p arbitrary: u)
  case Nil
  have "u = v" using valid_epath_nil_inv[OF Nil.prems] .
  then show ?case using N valid_epath_empty[of g v] is_epath_through_vset_nil[of g v S]
    by (intro exI[where x=v] exI[where x="[]"] exI[where x="[]"]) auto
next
  case (Cons e p)
  obtain w where E: "step_aux g e u w" and W: "valid_epath g w p v"
    using valid_epath_cons_inv[OF Cons.prems] by blast
  show ?case
  proof (cases "S w")
    case True
    obtain x a b where A: "is_epath_through_vset g w a x S" and X: "\<not> S x"
      and B: "valid_epath g x b v" and P: "p = a @ b" using Cons.IH[OF W] by blast
    have "is_epath_through_vset g u (e # a) x S" by (rule is_epath_through_vset_cons[OF A True E])
    then show ?thesis using X B P by (intro exI[where x=x] exI[where x="e # a"] exI[where x=b]) auto
  next
    case False
    show ?thesis using is_epath_through_vset_single[OF E, of S] W False
      by (intro exI[where x=w] exI[where x="[e]"] exI[where x=p]) auto
  qed
qed

theorem is_epath_through_vset_app_inv:
  assumes H: "is_epath_through_vset g u (p1 @ p2) v S" and N1: "p1 \<noteq> []" and N2: "p2 \<noteq> []"
  shows "\<exists>x. S x \<and> is_epath_through_vset g u p1 x S \<and> is_epath_through_vset g x p2 v S"
proof -
  have V: "valid_epath g u (p1 @ p2) v" using H unfolding is_epath_through_vset_def by blast
  obtain x where A: "valid_epath g u p1 x" and B: "valid_epath g x p2 v"
    using valid_epath_app_inv[OF V] by blast
  have SX: "S x" using H N1 N2 A unfolding is_epath_through_vset_def by blast
  have TA: "is_epath_through_vset g u p1 x S"
    unfolding is_epath_through_vset_def
  proof (intro conjI allI impI)
    show "valid_epath g u p1 x" by (rule A)
  next
    fix a b y
    assume AN: "a \<noteq> []" and BN: "b \<noteq> []" and P: "p1 = a @ b" and Q: "valid_epath g u a y"
    show "S y" using H AN N2 P Q unfolding is_epath_through_vset_def
      by (metis append_assoc append_is_Nil_conv)
  qed
  have TB: "is_epath_through_vset g x p2 v S"
    unfolding is_epath_through_vset_def
  proof (intro conjI allI impI)
    show "valid_epath g x p2 v" by (rule B)
  next
    fix a b y
    assume AN: "a \<noteq> []" and BN: "b \<noteq> []" and P: "p2 = a @ b" and Q: "valid_epath g x a y"
    have Q': "valid_epath g u (p1 @ a) y" by (rule valid_epath_app[OF A Q])
    show "S y" using H N1 BN P Q' unfolding is_epath_through_vset_def
      by (metis append_assoc append_is_Nil_conv)
  qed
  show ?thesis using SX TA TB by blast
qed

end
end

context EdgeWeight
begin
definition epath_weight :: "'g \<Rightarrow> 'e list \<Rightarrow> int option" where
  "epath_weight g p = foldr Z_op_plus (map (weight g) p) (Some 0)"

theorem epath_weight_nil: "epath_weight g [] = Some 0"
  by (simp add: epath_weight_def)

theorem epath_weight_single: "epath_weight g [e] = weight g e"
  by (simp add: epath_weight_def Z_op_plus_O_r)

theorem epath_weight_cons: "epath_weight g (e # p) = Z_op_plus (weight g e) (epath_weight g p)"
  by (simp add: epath_weight_def)

theorem epath_weight_app_assoc:
  "epath_weight g (p1 @ p2) = Z_op_plus (epath_weight g p1) (epath_weight g p2)"
  unfolding epath_weight_def
  using Zlist_sum_app[of "map (weight g) p1" "map (weight g) p2"]
  by (simp add: Zlist_sum_def)
end

locale WeightedEPath_Operations = Path_Operations pg pd + EdgeWeight weight
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option"
begin

definition min_object_weight_epath :: "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> 'e list \<Rightarrow> bool" where
  "min_object_weight_epath g u v p \<longleftrightarrow>
    min_object_of_subset Z_op_le (\<lambda>q. valid_epath g u q v) (epath_weight g) p"

definition min_value_weight_epath :: "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> int option \<Rightarrow> bool" where
  "min_value_weight_epath g u v z \<longleftrightarrow>
    min_value_of_subset_with_default Z_op_le (\<lambda>p. valid_epath g u p v) (epath_weight g) None z"

definition shortest_path_relaxation_bounded :: "'g \<Rightarrow> 'v \<Rightarrow> int \<Rightarrow> bool" where
  "shortest_path_relaxation_bounded g src bound \<longleftrightarrow>
    (\<forall>u v e du w. vvalid g u \<longrightarrow> vvalid g v \<longrightarrow> step_aux g e u v \<longrightarrow>
      min_value_weight_epath g src u (Some du) \<longrightarrow> weight g e = Some w \<longrightarrow> 0 \<le> du + w \<and> du + w < bound)"

definition min_object_weight_epath_in_vset ::
  "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> 'e list \<Rightarrow> bool" where
  "min_object_weight_epath_in_vset g u v S p \<longleftrightarrow>
    min_object_of_subset Z_op_le (\<lambda>q. is_epath_through_vset g u q v S) (epath_weight g) p"

definition min_value_weight_epath_in_vset ::
  "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> int option \<Rightarrow> bool" where
  "min_value_weight_epath_in_vset g u v S z \<longleftrightarrow>
    min_value_of_subset_with_default Z_op_le (\<lambda>p. is_epath_through_vset g u p v S) (epath_weight g) None z"

context includes proper_relation_syntax
begin
lemma min_value_weight_epath_in_vset_Proper:
  "Proper ((=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r Sets.lift_equiv (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=))
    min_value_weight_epath_in_vset"
  unfolding Proper_def respectful_def Sets.lift_equiv_def min_value_weight_epath_in_vset_def
    MaxMin.min_value_of_subset_with_default_def MaxMin.min_value_of_subset_def
    MaxMin.min_object_of_subset_def is_epath_through_vset_def by auto
end

theorem min_value_weight_epath_unique:
  "min_value_weight_epath g u v z1 \<Longrightarrow> min_value_weight_epath g u v z2 \<Longrightarrow> z1 = z2"
  unfolding min_value_weight_epath_def by (rule MaxMin.min_default_unique[OF Z_op_le_TotalOrder])

lemma min_value_weight_epath_in_vset_subset:
  assumes A: "min_value_weight_epath_in_vset g u v S1 z1"
    and S: "\<And>x. S1 x \<Longrightarrow> S2 x"
    and B: "min_value_weight_epath_in_vset g u v S2 z2"
  shows "Z_op_le z2 z1"
  using A B unfolding min_value_weight_epath_in_vset_def
  by (rule MaxMin.min_default_le[OF Z_op_le_TotalOrder])
    (auto intro: is_epath_through_vset_subset S Z_op_le_refl)

lemma min_value_weight_epath_in_vset_universe:
  assumes A: "min_value_weight_epath g u v z1" and B: "min_value_weight_epath_in_vset g u v S z2"
  shows "Z_op_le z1 z2"
  using B A unfolding min_value_weight_epath_in_vset_def min_value_weight_epath_def
  by (rule MaxMin.min_default_le[OF Z_op_le_TotalOrder])
    (auto simp: is_epath_through_vset_def intro: Z_op_le_refl)

theorem min_value_weight_epath_in_vset_determin:
  assumes A: "min_value_weight_epath g u v z1" and B: "min_value_weight_epath_in_vset g u v S1 z1"
    and S: "\<And>x. S1 x \<Longrightarrow> S2 x" and C: "min_value_weight_epath_in_vset g u v S2 z2"
  shows "z1 = z2"
proof (rule Z_op_le_antisym)
  show "Z_op_le z1 z2" by (rule min_value_weight_epath_in_vset_universe[OF A C])
  show "Z_op_le z2 z1" by (rule min_value_weight_epath_in_vset_subset[OF B S C])
qed
end

end
