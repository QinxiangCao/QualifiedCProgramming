theory Graph_Walks
  imports Main
begin

fun vertex_walk :: "('v \<Rightarrow> 'v \<Rightarrow> bool) \<Rightarrow> 'v \<Rightarrow> 'v list \<Rightarrow> 'v \<Rightarrow> bool" where
  "vertex_walk R u [] v = False"
| "vertex_walk R u [x] v = (u = x \<and> v = x)"
| "vertex_walk R u (x # y # xs) v = (u = x \<and> R x y \<and> vertex_walk R y (y # xs) v)"

lemma vertex_walk_ends:
  "vertex_walk R u p v \<Longrightarrow> p \<noteq> [] \<and> hd p = u \<and> last p = v"
  by (induction R u p v rule: vertex_walk.induct) auto

lemma vertex_walk_cons:
  "R u w \<Longrightarrow> vertex_walk R w p v \<Longrightarrow> vertex_walk R u (u # p) v"
  by (cases p; cases "tl p") auto

lemma vertex_walk_cons_inv:
  "vertex_walk R u (x # p) v \<Longrightarrow>
    u = x \<and> ((p = [] \<and> v = x) \<or> (\<exists>w. R x w \<and> vertex_walk R w p v))"
  by (cases p) auto

lemma vertex_walk_split:
  "vertex_walk R u (xs @ x # ys) v \<longleftrightarrow>
    vertex_walk R u (xs @ [x]) x \<and> vertex_walk R x (x # ys) v"
proof (induction xs arbitrary: u)
  case Nil then show ?case by (cases ys) auto
next
  case (Cons a xs)
  note IH = Cons.IH
  show ?case
  proof (cases xs)
    case Nil
    then show ?thesis by (simp only: append.simps vertex_walk.simps) blast
  next
    case (Cons b bs)
    have H: "vertex_walk R b (b # bs @ x # ys) v \<longleftrightarrow>
      vertex_walk R b (b # bs @ [x]) x \<and> vertex_walk R x (x # ys) v"
      using IH[of b] by (simp only: Cons append.simps)
    show ?thesis using H by (simp only: Cons append.simps vertex_walk.simps) blast
  qed
qed

lemma vertex_walk_app:
  assumes A: "vertex_walk R u p v" and B: "vertex_walk R v q w"
  shows "vertex_walk R u (p @ tl q) w"
proof -
  have P: "p = butlast p @ [v]" using vertex_walk_ends[OF A]
    by (metis append_butlast_last_id)
  have Q: "q = v # tl q" using vertex_walk_ends[OF B] by (cases q) auto
  have WP: "vertex_walk R u (butlast p @ [v]) v" using A P by metis
  have WQ: "vertex_walk R v (v # tl q) w" using B Q by metis
  have W: "vertex_walk R u (butlast p @ v # tl q) w"
    using WP WQ vertex_walk_split[of R u "butlast p" v "tl q" w] by blast
  have E: "p @ tl q = butlast p @ v # tl q" by (subst P) simp
  show ?thesis by (subst E) (rule W)
qed

lemma vertex_walk_snoc:
  "vertex_walk R u p v \<Longrightarrow> R v w \<Longrightarrow> vertex_walk R u (p @ [w]) w"
  using vertex_walk_app[of R u p v "[v,w]" w] by simp

lemma vertex_walk_snoc_inv:
  "vertex_walk R u (p @ [z,v]) v \<Longrightarrow> vertex_walk R u (p @ [z]) z \<and> R z v"
  using vertex_walk_split[of R u p z "[v]" v] by simp

lemma vertex_walk_reachable:
  "vertex_walk R u p v \<Longrightarrow> rtranclp R u v"
  by (induction R u p v rule: vertex_walk.induct)
    (auto intro: converse_rtranclp_into_rtranclp)

fun edge_walk :: "('e \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool) \<Rightarrow> 'v \<Rightarrow> 'e list \<Rightarrow> 'v \<Rightarrow> bool" where
  "edge_walk R u [] v = (u = v)"
| "edge_walk R u (e # es) v = (\<exists>w. R e u w \<and> edge_walk R w es v)"

lemma edge_walk_append:
  "edge_walk R u (xs @ ys) v \<longleftrightarrow> (\<exists>w. edge_walk R u xs w \<and> edge_walk R w ys v)"
  by (induction xs arbitrary: u) auto

lemma edge_walk_snoc:
  "edge_walk R u (xs @ [e]) v \<longleftrightarrow> (\<exists>w. edge_walk R u xs w \<and> R e w v)"
  by (simp add: edge_walk_append)

lemma edge_walk_reachable:
  "edge_walk R u p v \<Longrightarrow> rtranclp (\<lambda>x y. \<exists>e. R e x y) u v"
  by (induction p arbitrary: u) (auto intro: converse_rtranclp_into_rtranclp)

lemma edge_walk_rev:
  assumes SYM: "\<And>e u v. R e u v \<Longrightarrow> R e v u" and W: "edge_walk R u p v"
  shows "edge_walk R v (rev p) u"
  using W by (induction p arbitrary: u) (auto simp: edge_walk_snoc intro: SYM)

end
