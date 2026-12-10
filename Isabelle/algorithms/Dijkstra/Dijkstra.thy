theory Dijkstra
  imports Algorithm_MapLib "GraphLib.dijkstra"
begin

record 'v St =
  visited :: "'v \<Rightarrow> bool"
  dist :: "'v \<Rightarrow> int option"

locale Dijkstra_Operations = Mapping eq_dec + WeightedEPath_Operations pg pd weight
  for eq_dec :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and pg :: "('g,'v,'e) graph_data" and pd :: "('g,'v,'e,'p) path_data"
    and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option" +
  fixes g :: 'g and src :: 'v
begin

unbundle StateRelBasic.monad_syntax

definition initSt :: "'v St" where
  "initSt = \<lparr>visited = (\<lambda>_. False), dist = (\<lambda>v. if eq_dec v src then Some 0 else None)\<rparr>"

definition visit :: "'v \<Rightarrow> ('v St,unit) program" where
  "visit u = update' (\<lambda>s. s\<lparr>visited := (\<lambda>v. visited s v \<or> v=u)\<rparr>)"

definition relax_edge :: "'v \<Rightarrow> 'e \<Rightarrow> ('v St,unit) program" where
  "relax_edge u e = test (\<lambda>s. \<exists>v. step_aux g e u v);;
    v <- get (\<lambda>s v. step_aux g e u v);;
    update' (\<lambda>s. s\<lparr>dist := (v !-> Z_op_min (dist s v) (Z_op_plus (dist s u) (weight g e)); dist s)\<rparr>)"

definition process_vertex :: "'v \<Rightarrow> ('v St,unit) program" where
  "process_vertex u = visit u;; forset (\<lambda>e. \<exists>v. step_aux g e u v) (relax_edge u)"

definition unvisited :: "'v St \<Rightarrow> 'v \<Rightarrow> bool" where
  "unvisited s u \<longleftrightarrow> \<not> visited s u"

definition select_min_vertex :: "('v St,'v) program" where
  "select_min_vertex = get (\<lambda>s u. min_object_of_subset Z_op_le (unvisited s) (dist s) u)"

definition unvisited_no_reachable :: "'v St \<Rightarrow> bool" where
  "unvisited_no_reachable s \<longleftrightarrow> (\<forall>v. unvisited s v \<longrightarrow> \<not> reachable g src v)"

definition body :: "('v St,(unit,unit) CntOrBrk) program" where
  "body = choice
    (test (\<lambda>s. \<not> unvisited_no_reachable s);;
      u <- select_min_vertex;; process_vertex u;; StateRelMonad.ret (by_continue ()))
    (test unvisited_no_reachable;; StateRelMonad.ret (by_break ()))"

definition Dijkstra :: "('v St,unit) program" where
  "Dijkstra = repeat_break (\<lambda>_. body) ()"

definition distance_correct :: "'v St \<Rightarrow> bool" where
  "distance_correct s \<longleftrightarrow> (\<forall>u. reachable g src u \<longrightarrow> min_value_weight_epath g src u (dist s u))"

definition visited_dist_final :: "'v St \<Rightarrow> bool" where
  "visited_dist_final s \<longleftrightarrow> (\<forall>v. visited s v \<longrightarrow>
    min_value_weight_epath g src v (dist s v) \<and>
    min_value_weight_epath_in_vset g src v (visited s) (dist s v))"

definition unvisited_dist_optimal :: "'v St \<Rightarrow> bool" where
  "unvisited_dist_optimal s \<longleftrightarrow> (\<forall>v. \<not> visited s v \<longrightarrow>
    min_value_weight_epath_in_vset g src v (visited s) (dist s v))"

definition visited_le_unvisited :: "'v St \<Rightarrow> bool" where
  "visited_le_unvisited s \<longleftrightarrow> (\<forall>u v. visited s u \<longrightarrow> \<not> visited s v \<longrightarrow> Z_op_le (dist s u) (dist s v))"

definition reachable_visited :: "'v St \<Rightarrow> bool" where
  "reachable_visited s \<longleftrightarrow> (\<forall>v. reachable g src v \<longrightarrow> visited s v)"

lemma init_unvisited_reachable: "\<not> unvisited_no_reachable initSt"
  unfolding unvisited_no_reachable_def unvisited_def initSt_def reachable_def by auto

lemma break_cond_implies_reachable_visited:
  "unvisited_no_reachable s \<Longrightarrow> reachable_visited s"
  unfolding unvisited_no_reachable_def reachable_visited_def unvisited_def by blast

definition first_step_invariant :: "('e \<Rightarrow> bool) \<Rightarrow> 'v St \<Rightarrow> bool" where
  "first_step_invariant done s \<longleftrightarrow>
    visited s = (\<lambda>v. v=src) \<and> dist s src = Some 0 \<and>
    (\<forall>v e. v\<noteq>src \<longrightarrow> done e \<longrightarrow> step_aux g e src v \<longrightarrow> dist s v = weight g e) \<and>
    (\<forall>v. v\<noteq>src \<longrightarrow> (\<forall>e. done e \<longrightarrow> \<not> step_aux g e src v) \<longrightarrow> dist s v=None)"

unbundle proper_relation_syntax

lemma step_invariant_proper:
  "Proper (Sets.lift_equiv (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>)) first_step_invariant"
  by (simp add: isabelle_predicate_equivalence Proper_def respectful_def)

end

locale Dijkstra_Context = Dijkstra_Operations eq_dec pg pd weight g src +
  Destruct1nPath pg pd empty_path single_path concat_path destruct_1n_path
  for eq_dec :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and pg :: "('g,'v,'e) graph_data" and pd :: "('g,'v,'e,'p) path_data"
    and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option" and g :: 'g and src :: 'v
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and destruct_1n_path :: "'g \<Rightarrow> 'p \<Rightarrow> ('p,'e,'v) PathConsView" +
  fixes gvalid :: "'g \<Rightarrow> bool"
  assumes UD: "StepUniqueDirected pg gvalid" and SG: "SimpleGraph pg gvalid" and G: "gvalid g"
    and NN: "EdgeWeight.nonnegative_edges weight g"
begin

sublocale SG: SimpleGraph pg gvalid by (rule SG)
sublocale UD: StepUniqueDirected pg gvalid by (rule UD)

context
  assumes EQ: "\<And>x y. eq_dec x y \<longleftrightarrow> x=y"
begin

lemma isabelle_initial_path_single:
  assumes NE: "v\<noteq>src" and P: "is_epath_through_vset g src p v (\<lambda>x. x=src)"
  shows "\<exists>e. p=[e] \<and> step_aux g e src v"
proof (cases p)
  case Nil
  have V: "valid_epath g src [] v" using P Nil unfolding is_epath_through_vset_def by blast
  have "src=v" by (rule valid_epath_nil_inv[OF V])
  then show ?thesis using NE by simp
next
  case (Cons e es)
  have V: "valid_epath g src (e#es) v" using P Cons unfolding is_epath_through_vset_def by blast
  obtain x where E: "step_aux g e src x" and REST: "valid_epath g x es v"
    using valid_epath_cons_inv[OF V] by blast
  show ?thesis
  proof (cases es)
    case Nil
    have V0: "valid_epath g x [] v" using REST Nil by simp
    have "x=v" by (rule valid_epath_nil_inv[OF V0])
    then show ?thesis using E Cons Nil by blast
  next
    case (Cons f fs)
    have S: "valid_epath g src [e] x" by (rule valid_epath_single[OF E])
    have C: "\<forall>p1 p2 x. p1\<noteq>[] \<longrightarrow> p2\<noteq>[] \<longrightarrow> p=p1@p2 \<longrightarrow> valid_epath g src p1 x \<longrightarrow> x=src"
      using P unfolding is_epath_through_vset_def by blast
    have "x=src" using C[rule_format, of "[e]" es x] Cons S \<open>p=e#es\<close> by simp
    then show ?thesis using SG.no_self_loop[OF G, where e=e and x=src] E by simp
  qed
qed

lemma isabelle_first_step_update:
  assumes I: "first_step_invariant processed s" and N: "\<not> processed e" and E: "step_aux g e src v"
  shows "first_step_invariant (\<lambda>f. processed f \<or> f=e)
    (s\<lparr>dist := t_set (dist s) v (Z_op_min (dist s v) (Z_op_plus (dist s src) (weight g e)))\<rparr>)"
proof -
  have V: "v\<noteq>src" using SG.no_self_loop[OF G] E by blast
  have FRESH: "\<And>f. processed f \<Longrightarrow> \<not> step_aux g f src v"
    using SG.no_multiple_edge[OF G] E N by blast
  have DV: "dist s v=None" and DS: "dist s src=Some 0"
    using I V FRESH unfolding first_step_invariant_def by blast+
  have VALUE: "Z_op_min (dist s v) (Z_op_plus (dist s src) (weight g e)) = weight g e"
    by (simp add: DV DS Z_op_plus_O_l Z_op_min_def split: option.splits)
  have OLD: "\<And>w f. w\<noteq>src \<Longrightarrow> processed f \<Longrightarrow> step_aux g f src w \<Longrightarrow> dist s w=weight g f"
    and NONE: "\<And>w. w\<noteq>src \<Longrightarrow> (\<And>f. processed f \<Longrightarrow> \<not> step_aux g f src w) \<Longrightarrow> dist s w=None"
    and VIS: "visited s=(\<lambda>w. w=src)"
    using I unfolding first_step_invariant_def by blast+
  have END: "\<And>w. step_aux g e src w \<Longrightarrow> w=v"
    using UD.step_aux_unique[OF G E] by blast
  let ?s' = "s\<lparr>dist := t_set (dist s) v (Z_op_min (dist s v) (Z_op_plus (dist s src) (weight g e)))\<rparr>"
  have SRC: "dist ?s' src=Some 0" using V DS by (simp add: Mapping.t_set_def EQ)
  have NEW: "dist ?s' w=weight g f"
    if W: "w\<noteq>src" and F: "processed f \<or> f=e" and S: "step_aux g f src w" for w f
  proof (cases "processed f")
    case True
    have WV: "w\<noteq>v" using FRESH[OF True] S by blast
    have D: "dist s w=weight g f" by (rule OLD[OF W True S])
    show "dist ?s' w=weight g f" using WV D by (auto simp: Mapping.t_set_def EQ)
  next
    case False
    have FE: "f=e" using F False by blast
    have WV: "w=v" by (rule END) (use S FE in simp)
    show "dist ?s' w=weight g f" by (simp add: WV FE Mapping.t_set_def EQ VALUE)
  qed
  have EMPTY: "dist ?s' w=None"
    if W: "w\<noteq>src" and NO: "\<And>f. processed f \<or> f=e \<Longrightarrow> \<not> step_aux g f src w" for w
  proof -
    have WV: "w\<noteq>v" using NO[of e] E by auto
    have D: "dist s w=None" by (rule NONE[OF W]) (use NO in blast)
    show "dist ?s' w=None" using WV D by (auto simp: Mapping.t_set_def EQ)
  qed
  show ?thesis using VIS SRC NEW EMPTY unfolding first_step_invariant_def by auto
qed

lemma isabelle_first_step_final:
  assumes I: "first_step_invariant (\<lambda>e. \<exists>v. step_aux g e src v) s"
  shows "visited_dist_final s \<and> unvisited_dist_optimal s \<and> visited_le_unvisited s"
proof -
  have VIS: "visited s=(\<lambda>v. v=src)" and DS: "dist s src=Some 0"
    and EDGE: "\<And>v e. v\<noteq>src \<Longrightarrow> step_aux g e src v \<Longrightarrow> dist s v=weight g e"
    and NONE: "\<And>v. v\<noteq>src \<Longrightarrow> (\<And>e. \<not> step_aux g e src v) \<Longrightarrow> dist s v=None"
    using I unfolding first_step_invariant_def by blast+
  have FINAL: "visited_dist_final s"
    unfolding visited_dist_final_def VIS
    using min_value_weight_epath_refl[OF NN] min_value_weight_epath_in_vset_refl[OF NN]
    by (auto simp: DS)
  have OPT: "min_value_weight_epath_in_vset g src v (visited s) (dist s v)" if V: "v\<noteq>src" for v
  proof (cases "\<exists>e. step_aux g e src v")
    case True
    then obtain e where E: "step_aux g e src v" by blast
    have DV: "dist s v=weight g e" by (rule EDGE[OF V E])
    have COST: "epath_weight g p=weight g e" if P: "is_epath_through_vset g src p v (visited s)" for p
    proof -
      have PP: "is_epath_through_vset g src p v (\<lambda>x. x=src)" using P by (simp only: VIS)
      obtain f where P': "p=[f]" and F: "step_aux g f src v"
        using isabelle_initial_path_single[OF V PP] by blast
      have "f=e" by (rule SG.no_multiple_edge[OF G F E])
      then show ?thesis by (simp add: P' epath_weight_single)
    qed
    have PATH: "is_epath_through_vset g src [e] v (visited s)"
      by (rule is_epath_through_vset_single[OF E])
    show ?thesis unfolding min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff
      using COST PATH DV by (metis epath_weight_single Z_op_le_refl)
  next
    case False
    have DV: "dist s v=None" using NONE[OF V] False by blast
    have NO: "\<And>p. \<not> is_epath_through_vset g src p v (visited s)"
    proof
      fix p assume P: "is_epath_through_vset g src p v (visited s)"
      have PP: "is_epath_through_vset g src p v (\<lambda>x. x=src)" using P by (simp only: VIS)
      show False using isabelle_initial_path_single[OF V PP] False by blast
    qed
    show ?thesis unfolding min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff
      using NO DV by blast
  qed
  have NONNEG: "Z_op_le (Some 0) (dist s v)" for v
  proof (cases "v=src")
    case True then show ?thesis by (simp add: DS Z_op_le_refl)
  next
    case V: False
    show ?thesis
    proof (cases "\<exists>e. step_aux g e src v")
      case True
      then obtain e where E: "step_aux g e src v" by blast
      have DV: "dist s v=weight g e" by (rule EDGE[OF V E])
      show ?thesis using NN unfolding EdgeWeight.nonnegative_edges_def DV by blast
    next
      case False
      have DV: "dist s v=None" by (rule NONE[OF V]) (use False in blast)
      show ?thesis by (simp add: DV Z_op_le_none_r)
    qed
  qed
  show ?thesis using FINAL OPT NONNEG VIS DS
    unfolding unvisited_dist_optimal_def visited_le_unvisited_def by auto
qed

theorem Dijkstra_first_step:
  "Hoare (\<lambda>s. s=initSt) body
    (\<lambda>_ s. visited_dist_final s \<and> unvisited_dist_optimal s \<and> visited_le_unvisited s)"
proof -
  let ?U = "\<lambda>e. \<exists>v. step_aux g e src v"
  let ?Q = "\<lambda>(_::(unit,unit) CntOrBrk) s. visited_dist_final s \<and> unvisited_dist_optimal s \<and> visited_le_unvisited s"
  have run: "relax_edge src e s r t \<longleftrightarrow>
    (\<exists>v. step_aux g e src v \<and> t=s\<lparr>dist := t_set (dist s) v (Z_op_min (dist s v) (Z_op_plus (dist s src) (weight g e)))\<rparr>)" for e s r t
    by (auto simp: relax_edge_def dictionary_bind_evaluation StateRelMonad.bind_def test_def get_def update'_def update_def)
  have loop: "Hoare (first_step_invariant (\<lambda>_. False)) (forset ?U (relax_edge src))
    (\<lambda>_ s. first_step_invariant ?U s)"
  proof (rule StateRelHoare.Hoare_forset)
    show "Proper (respectful (=) (respectful (=) (=))) first_step_invariant"
      by (simp add: Proper_def respectful_def)
  next
    fix processed e
    assume "processed \<le> ?U" and "?U e" and N: "\<not> processed e"
    show "Hoare (first_step_invariant processed) (relax_edge src e)
      (\<lambda>_ s. first_step_invariant (\<lambda>f. processed f \<or> f=e) s)"
      unfolding Hoare_def run using isabelle_first_step_update N by blast
  qed
  have SELECT: "u=src" if "select_min_vertex initSt u t" for u t
    using that unfolding select_min_vertex_def get_def min_object_of_subset_def unvisited_def initSt_def
    by (auto simp: EQ Z_op_le_def split: if_splits)
  have INIT: "first_step_invariant (\<lambda>_. False) (initSt\<lparr>visited := (\<lambda>v. visited initSt v \<or> v=src)\<rparr>)"
    by (simp add: first_step_invariant_def initSt_def EQ)
  let ?J = "\<lambda>s. visited_dist_final s \<and> unvisited_dist_optimal s \<and> visited_le_unvisited s"
  have LOOP: "Hoare (first_step_invariant (\<lambda>_. False)) (forset ?U (relax_edge src)) (\<lambda>_. ?J)"
  proof (rule StateRelHoare.Hoare_conseq_post)
    show "\<And>r s. first_step_invariant ?U s \<Longrightarrow> ?J s" by (rule isabelle_first_step_final)
    show "Hoare (first_step_invariant (\<lambda>_. False)) (forset ?U (relax_edge src))
      (\<lambda>_ s. first_step_invariant ?U s)" by (rule loop)
  qed
  have VISIT: "Hoare (\<lambda>s. s=initSt) (visit src) (\<lambda>_. first_step_invariant (\<lambda>_. False))"
    using INIT by (auto simp: Hoare_def visit_def update'_def update_def)
  have PROC: "Hoare (\<lambda>s. s=initSt) (process_vertex src) (\<lambda>_. ?J)"
    unfolding process_vertex_def dictionary_bind_evaluation
    by (rule StateRelHoare.Hoare_bind[OF VISIT]; rule LOOP)
  have SEL: "Hoare (\<lambda>s. s=initSt) select_min_vertex (\<lambda>u s. u=src \<and> s=initSt)"
    using SELECT unfolding Hoare_def select_min_vertex_def get_def by auto
  have PROC_u: "Hoare (\<lambda>s. u=src \<and> s=initSt) (process_vertex u) (\<lambda>_. ?J)" for u
    using PROC by (cases "u=src") (simp_all add: Hoare_def)
  have RET: "Hoare ?J (StateRelMonad.ret (by_continue ())) ?Q"
    by (auto simp: Hoare_def StateRelMonad.ret_def)
  let ?REST = "StateRelMonad.bind select_min_vertex (\<lambda>u.
    StateRelMonad.bind (process_vertex u) (\<lambda>_. StateRelMonad.ret (by_continue ())))"
  have FIRST: "Hoare (\<lambda>s. s=initSt) ?REST ?Q"
    by (rule StateRelHoare.Hoare_bind[OF SEL]; rule StateRelHoare.Hoare_bind[OF PROC_u]; rule RET)
  have A: "Hoare (\<lambda>s. s=initSt)
    (StateRelMonad.bind (test (\<lambda>s. \<not> unvisited_no_reachable s)) (\<lambda>_. ?REST)) ?Q"
    apply (rule StateRelHoare.Hoare_assume_bind)
    using FIRST unfolding Hoare_def by blast
  have B: "Hoare (\<lambda>s. s=initSt)
    (StateRelMonad.bind (test unvisited_no_reachable) (\<lambda>_. StateRelMonad.ret (by_break ()))) ?Q"
    using init_unvisited_reachable
    by (auto simp: Hoare_def StateRelMonad.bind_def StateRelMonad.ret_def test_def)
  show ?thesis unfolding body_def dictionary_bind_evaluation
    by (rule StateRelHoare.Hoare_choice[OF A B])
qed

end

end

context Dijkstra_Operations
begin

definition relax_step_invariant :: "'v \<Rightarrow> 'v St \<Rightarrow> ('e \<Rightarrow> bool) \<Rightarrow> 'v St \<Rightarrow> bool" where
  "relax_step_invariant u s0 processed s \<longleftrightarrow>
    visited s=visited s0 \<and> dist s u=dist s0 u \<and>
    (\<forall>v e. v\<noteq>u \<longrightarrow> processed e \<longrightarrow> step_aux g e u v \<longrightarrow>
      dist s v=Z_op_min (dist s0 v) (Z_op_plus (dist s0 u) (weight g e))) \<and>
    (\<forall>v. v\<noteq>u \<longrightarrow> (\<forall>e. processed e \<longrightarrow> \<not> step_aux g e u v) \<longrightarrow> dist s v=dist s0 v)"

unbundle proper_relation_syntax

lemma relax_step_invariant_proper:
  "Proper (Sets.lift_equiv (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>)) (relax_step_invariant u s0)"
  by (simp add: isabelle_predicate_equivalence Proper_def respectful_def)

end

context Dijkstra_Context
begin

lemma isabelle_restricted_extension:
  assumes GLOBAL: "min_value_weight_epath g src v d"
    and OLD: "min_value_weight_epath_in_vset g src v S d"
    and SUB: "\<And>x. S x \<Longrightarrow> T x"
  shows "min_value_weight_epath_in_vset g src v T d"
proof -
  have LOW: "\<And>p. valid_epath g src p v \<Longrightarrow> Z_op_le d (epath_weight g p)"
    using GLOBAL unfolding min_value_weight_epath_def isabelle_Z_min_default_iff by blast
  have WIT: "d=None \<or> (\<exists>p. is_epath_through_vset g src p v T \<and> epath_weight g p=d)"
  proof (cases "d=None")
    case True then show ?thesis by blast
  next
    case False
    obtain p where P: "is_epath_through_vset g src p v S" and D: "epath_weight g p=d"
      using OLD False unfolding min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff by blast
    have "is_epath_through_vset g src p v T" by (rule is_epath_through_vset_subset[OF P SUB])
    then show ?thesis using D by blast
  qed
  show ?thesis unfolding min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff
    using LOW WIT unfolding is_epath_through_vset_def by blast
qed

lemma isabelle_Z_op_min_lower:
  "Z_op_le z x \<Longrightarrow> Z_op_le z y \<Longrightarrow> Z_op_le z (Z_op_min x y)"
  by (cases x; cases y; cases z) (auto simp: Z_op_le_def Z_op_min_def min_def)

theorem invariant_implies_final:
  assumes F: "visited_dist_final s0" and O: "unvisited_dist_optimal s0" and C: "visited_le_unvisited s0"
    and MIN: "min_object_of_subset Z_op_le (unvisited s0) (dist s0) u"
    and S1: "s1=s0\<lparr>visited := (\<lambda>v. visited s0 v \<or> v=u)\<rparr>"
    and INV: "relax_step_invariant u s1 (\<lambda>e. \<exists>v. step_aux g e u v) s"
  shows "visited_dist_final s \<and> unvisited_dist_optimal s \<and> visited_le_unvisited s"
proof -
  have NU: "\<not> visited s0 u" and ORDER: "\<And>v. \<not> visited s0 v \<Longrightarrow> Z_op_le (dist s0 u) (dist s0 v)"
    using MIN unfolding min_object_of_subset_def unvisited_def by blast+
  have VIS: "visited s=(\<lambda>v. visited s0 v \<or> v=u)" and DU: "dist s u=dist s0 u"
    and UPDATE: "\<And>v e. v\<noteq>u \<Longrightarrow> step_aux g e u v \<Longrightarrow>
      dist s v=Z_op_min (dist s0 v) (Z_op_plus (dist s0 u) (weight g e))"
    and NOEDGE: "\<And>v. v\<noteq>u \<Longrightarrow> (\<And>e. \<not> step_aux g e u v) \<Longrightarrow> dist s v=dist s0 v"
    using INV unfolding relax_step_invariant_def S1 by auto
  have INSIDE: "\<And>v. visited s0 v \<Longrightarrow> min_value_weight_epath g src v (dist s0 v) \<and>
    min_value_weight_epath_in_vset g src v (visited s0) (dist s0 v)"
    using F unfolding visited_dist_final_def by blast
  have OUTSIDE: "\<And>v. \<not> visited s0 v \<Longrightarrow> min_value_weight_epath_in_vset g src v (visited s0) (dist s0 v)"
    using O unfolding unvisited_dist_optimal_def by blast
  have CROSS: "\<And>x y. visited s0 x \<Longrightarrow> \<not> visited s0 y \<Longrightarrow> Z_op_le (dist s0 x) (dist s0 y)"
    using C unfolding visited_le_unvisited_def by blast
  have GREEDY: "min_value_weight_epath g src u (dist s0 u)"
    apply (rule dijkstra_greedy_choice_correct[OF NN UD G])
     apply (rule OUTSIDE)
     apply assumption
    using MIN by (simp add: unvisited_def[abs_def])
  have COPY: "dist s v=dist s0 v" if V: "visited s0 v \<or> v=u" for v
  proof (cases "v=u")
    case True then show ?thesis by (simp add: DU)
  next
    case NE: False
    have VV: "visited s0 v" using V NE by blast
    have GV: "min_value_weight_epath g src v (dist s0 v)" using INSIDE[OF VV] by blast
    show ?thesis
    proof (cases "\<exists>e. step_aux g e u v")
      case True
      then obtain e where E: "step_aux g e u v" by blast
      have B: "Z_op_le (dist s0 v) (Z_op_plus (dist s0 u) (weight g e))"
        by (rule dijkstra_visited_keep[OF GV OUTSIDE[OF NU] E])
      show ?thesis by (simp only: UPDATE[OF NE E] Z_op_le_min_l[OF B])
    next
      case False show ?thesis by (rule NOEDGE[OF NE]) (use False in blast)
    qed
  qed
  have FINAL: "visited_dist_final s"
    unfolding visited_dist_final_def
  proof (intro allI impI)
    fix v assume V: "visited s v"
    have V0: "visited s0 v \<or> v=u" using V VIS by simp
    have GLOBAL: "min_value_weight_epath g src v (dist s0 v)"
      and OLD: "min_value_weight_epath_in_vset g src v (visited s0) (dist s0 v)"
      using V0 INSIDE GREEDY OUTSIDE[OF NU] by blast+
    have NEW: "min_value_weight_epath_in_vset g src v (visited s) (dist s0 v)"
      by (rule isabelle_restricted_extension[OF GLOBAL OLD]) (simp add: VIS)
    show "min_value_weight_epath g src v (dist s v) \<and>
      min_value_weight_epath_in_vset g src v (visited s) (dist s v)"
      using GLOBAL NEW by (simp only: COPY[OF V0])
  qed
  have OPT: "unvisited_dist_optimal s"
    unfolding unvisited_dist_optimal_def
  proof (intro allI impI)
    fix v assume V: "\<not> visited s v"
    have NV: "\<not> visited s0 v" and NE: "v\<noteq>u" using V VIS by auto
    show "min_value_weight_epath_in_vset g src v (visited s) (dist s v)"
    proof (cases "\<exists>e. step_aux g e u v")
      case True
      then obtain e where E: "step_aux g e u v" by blast
      show ?thesis unfolding VIS UPDATE[OF NE E]
        apply (rule dijkstra_relax_edge_correct[OF NN UD G SG])
        using INSIDE OUTSIDE CROSS NU NV E by blast+
    next
      case False
      have D: "dist s v=dist s0 v" by (rule NOEDGE[OF NE]) (use False in blast)
      show ?thesis unfolding VIS D
        apply (rule dijkstra_relax_edge_correct'[OF NN UD G])
        using INSIDE OUTSIDE CROSS NU NV False by blast+
    qed
  qed
  have LOWER: "Z_op_le (dist s0 u) (dist s v)" if V: "\<not> visited s v" for v
  proof -
    have NV: "\<not> visited s0 v" and NE: "v\<noteq>u" using V VIS by auto
    show ?thesis
    proof (cases "\<exists>e. step_aux g e u v")
      case True
      then obtain e where E: "step_aux g e u v" by blast
      have N: "Z_op_le (Some 0) (weight g e)" using NN unfolding EdgeWeight.nonnegative_edges_def by blast
      have B: "Z_op_le (dist s0 u) (Z_op_plus (dist s0 u) (weight g e))"
        using Z_op_plus_mono[OF Z_op_le_refl N] by (simp add: Z_op_plus_O_r)
      show ?thesis unfolding UPDATE[OF NE E]
        by (rule isabelle_Z_op_min_lower[OF ORDER[OF NV] B])
    next
      case False
      have D: "dist s v=dist s0 v" by (rule NOEDGE[OF NE]) (use False in blast)
      show ?thesis unfolding D by (rule ORDER[OF NV])
    qed
  qed
  have ORDER': "visited_le_unvisited s"
    unfolding visited_le_unvisited_def
  proof (intro allI impI)
    fix x y assume X: "visited s x" and Y: "\<not> visited s y"
    have X0: "visited s0 x \<or> x=u" using X VIS by simp
    have L: "Z_op_le (dist s0 x) (dist s0 u)" using X0 CROSS[OF _ NU] Z_op_le_refl by blast
    show "Z_op_le (dist s x) (dist s y)"
      unfolding COPY[OF X0] by (rule Z_op_le_trans[OF L LOWER[OF Y]])
  qed
  show ?thesis using FINAL OPT ORDER' by blast
qed

context
  assumes EQ: "\<And>x y. eq_dec x y \<longleftrightarrow> x=y"
begin

lemma isabelle_relax_step_update:
  assumes I: "relax_step_invariant u base processed st" and N: "\<not> processed e" and E: "step_aux g e u v"
  shows "relax_step_invariant u base (\<lambda>f. processed f \<or> f=e)
    (st\<lparr>dist := t_set (dist st) v (Z_op_min (dist st v) (Z_op_plus (dist st u) (weight g e)))\<rparr>)"
proof -
  have V: "v\<noteq>u" using SG.no_self_loop[OF G] E by blast
  have FRESH: "\<And>f. processed f \<Longrightarrow> \<not> step_aux g f u v"
    using SG.no_multiple_edge[OF G] E N by blast
  have DV: "dist st v=dist base v" and DU: "dist st u=dist base u" and VIS: "visited st=visited base"
    using I V FRESH unfolding relax_step_invariant_def by blast+
  have OLD: "\<And>w f. w\<noteq>u \<Longrightarrow> processed f \<Longrightarrow> step_aux g f u w \<Longrightarrow>
    dist st w=Z_op_min (dist base w) (Z_op_plus (dist base u) (weight g f))"
    and NONE: "\<And>w. w\<noteq>u \<Longrightarrow> (\<And>f. processed f \<Longrightarrow> \<not> step_aux g f u w) \<Longrightarrow> dist st w=dist base w"
    using I unfolding relax_step_invariant_def by blast+
  have END: "\<And>w. step_aux g e u w \<Longrightarrow> w=v" using UD.step_aux_unique[OF G E] by blast
  let ?next = "st\<lparr>dist := t_set (dist st) v (Z_op_min (dist st v) (Z_op_plus (dist st u) (weight g e)))\<rparr>"
  have SOURCE: "dist ?next u=dist base u" using V DU by (simp add: Mapping.t_set_def EQ)
  have NEW: "dist ?next w=Z_op_min (dist base w) (Z_op_plus (dist base u) (weight g f))"
    if W: "w\<noteq>u" and F: "processed f \<or> f=e" and S: "step_aux g f u w" for w f
  proof (cases "processed f")
    case True
    have WV: "w\<noteq>v" using FRESH[OF True] S by blast
    have D: "dist st w=Z_op_min (dist base w) (Z_op_plus (dist base u) (weight g f))"
      by (rule OLD[OF W True S])
    show "dist ?next w=Z_op_min (dist base w) (Z_op_plus (dist base u) (weight g f))"
      using WV D by (auto simp: Mapping.t_set_def EQ)
  next
    case False
    have FE: "f=e" using F False by blast
    have WV: "w=v" by (rule END) (use S FE in simp)
    show "dist ?next w=Z_op_min (dist base w) (Z_op_plus (dist base u) (weight g f))"
      by (simp add: WV FE Mapping.t_set_def EQ DV DU)
  qed
  have EMPTY: "dist ?next w=dist base w"
    if W: "w\<noteq>u" and NO: "\<And>f. processed f \<or> f=e \<Longrightarrow> \<not> step_aux g f u w" for w
  proof -
    have WV: "w\<noteq>v" using NO[of e] E by auto
    have D: "dist st w=dist base w" by (rule NONE[OF W]) (use NO in blast)
    show "dist ?next w=dist base w" using WV D by (auto simp: Mapping.t_set_def EQ)
  qed
  show ?thesis using VIS SOURCE NEW EMPTY unfolding relax_step_invariant_def by auto
qed

lemma isabelle_process_vertex_correct:
  assumes F: "visited_dist_final initial" and O: "unvisited_dist_optimal initial" and C: "visited_le_unvisited initial"
    and MIN: "min_object_of_subset Z_op_le (unvisited initial) (dist initial) u"
  shows "Hoare (\<lambda>st. st=initial) (process_vertex u)
    (\<lambda>_ st. visited_dist_final st \<and> unvisited_dist_optimal st \<and> visited_le_unvisited st)"
proof -
  let ?base = "initial\<lparr>visited := (\<lambda>v. visited initial v \<or> v=u)\<rparr>"
  let ?U = "\<lambda>e. \<exists>v. step_aux g e u v"
  let ?J = "\<lambda>st. visited_dist_final st \<and> unvisited_dist_optimal st \<and> visited_le_unvisited st"
  have INIT: "relax_step_invariant u ?base (\<lambda>_. False) ?base" by (simp add: relax_step_invariant_def)
  have V: "Hoare (\<lambda>st. st=initial) (visit u) (\<lambda>_. relax_step_invariant u ?base (\<lambda>_. False))"
    using INIT by (auto simp: Hoare_def visit_def update'_def update_def)
  have RUN: "relax_edge u e st r en \<longleftrightarrow> (\<exists>v. step_aux g e u v \<and>
    en=st\<lparr>dist := t_set (dist st) v (Z_op_min (dist st v) (Z_op_plus (dist st u) (weight g e)))\<rparr>)" for e st r en
    by (auto simp: relax_edge_def dictionary_bind_evaluation StateRelMonad.bind_def test_def get_def update'_def update_def)
  have LOOP: "Hoare (relax_step_invariant u ?base (\<lambda>_. False)) (forset ?U (relax_edge u))
    (\<lambda>_ st. relax_step_invariant u ?base ?U st)"
  proof (rule StateRelHoare.Hoare_forset)
    show "Proper (respectful (=) (respectful (=) (=))) (relax_step_invariant u ?base)"
      by (simp add: Proper_def respectful_def)
  next
    fix processed e assume "processed \<le> ?U" and "?U e" and N: "\<not> processed e"
    show "Hoare (relax_step_invariant u ?base processed) (relax_edge u e)
      (\<lambda>_ st. relax_step_invariant u ?base (\<lambda>f. processed f \<or> f=e) st)"
      using isabelle_relax_step_update N unfolding Hoare_def RUN by blast
  qed
  have FINAL: "Hoare (relax_step_invariant u ?base (\<lambda>_. False)) (forset ?U (relax_edge u)) (\<lambda>_. ?J)"
  proof (rule StateRelHoare.Hoare_conseq_post)
    show "\<And>r st. relax_step_invariant u ?base ?U st \<Longrightarrow> ?J st"
      by (rule invariant_implies_final[OF F O C MIN refl])
    show "Hoare (relax_step_invariant u ?base (\<lambda>_. False)) (forset ?U (relax_edge u))
      (\<lambda>_ st. relax_step_invariant u ?base ?U st)" by (rule LOOP)
  qed
  show ?thesis unfolding process_vertex_def dictionary_bind_evaluation
    by (rule StateRelHoare.Hoare_bind[OF V]; rule FINAL)
qed

theorem Dijkstra_visited_dist_final:
  "Hoare (\<lambda>st. st=initSt) Dijkstra
    (\<lambda>_ st. visited_dist_final st \<and> unvisited_dist_optimal st \<and> visited_le_unvisited st)"
proof -
  let ?J = "\<lambda>st. visited_dist_final st \<and> unvisited_dist_optimal st \<and> visited_le_unvisited st"
  let ?I = "\<lambda>st. st=initSt \<or> ?J st"
  have SEL: "Hoare ?J select_min_vertex (\<lambda>u st. ?J st \<and> min_object_of_subset Z_op_le (unvisited st) (dist st) u)"
    by (auto simp: Hoare_def select_min_vertex_def get_def)
  have PROC: "Hoare (\<lambda>st. ?J st \<and> min_object_of_subset Z_op_le (unvisited st) (dist st) u) (process_vertex u) (\<lambda>_. ?J)" for u
  proof (rule StateRelHoare.Hoare_state_intro)
    fix initial assume J: "?J initial \<and> min_object_of_subset Z_op_le (unvisited initial) (dist initial) u"
    show "Hoare (\<lambda>st. st=initial) (process_vertex u) (\<lambda>_. ?J)"
      by (rule isabelle_process_vertex_correct) (use J in blast)+
  qed
  have RET: "Hoare ?J (StateRelMonad.ret r) (\<lambda>_. ?J)" for r
    by (auto simp: Hoare_def StateRelMonad.ret_def)
  have REST: "Hoare ?J (StateRelMonad.bind select_min_vertex (\<lambda>u.
    StateRelMonad.bind (process_vertex u) (\<lambda>_. StateRelMonad.ret (by_continue ())))) (\<lambda>_. ?J)"
    by (rule StateRelHoare.Hoare_bind[OF SEL]; rule StateRelHoare.Hoare_bind[OF PROC]; rule RET)
  have A: "Hoare ?J (StateRelMonad.bind (test (\<lambda>st. \<not> unvisited_no_reachable st))
    (\<lambda>_. StateRelMonad.bind select_min_vertex (\<lambda>u.
      StateRelMonad.bind (process_vertex u) (\<lambda>_. StateRelMonad.ret (by_continue ()))))) (\<lambda>_. ?J)"
    apply (rule StateRelHoare.Hoare_assume_bind)
    using REST unfolding Hoare_def by blast
  have B: "Hoare ?J (StateRelMonad.bind (test unvisited_no_reachable) (\<lambda>_. StateRelMonad.ret (by_break ()))) (\<lambda>_. ?J)"
    by (auto simp: Hoare_def StateRelMonad.bind_def StateRelMonad.ret_def test_def)
  have PRESERVE: "Hoare ?J body (\<lambda>_. ?J)"
    unfolding body_def dictionary_bind_evaluation by (rule StateRelHoare.Hoare_choice[OF A B])
  have BODY: "Hoare ?I body (\<lambda>_. ?J)"
    using PRESERVE Dijkstra_first_step[OF EQ] unfolding Hoare_def by blast
  have LOOP: "Hoare ?I Dijkstra (\<lambda>_. ?J)"
    unfolding Dijkstra_def
  proof (rule StateRelHoare.Hoare_repeat_break[where P="\<lambda>_. ?I"])
    fix a :: unit
    show "Hoare ?I body (\<lambda>r st. case r of by_continue a \<Rightarrow> ?I st | by_break b \<Rightarrow> ?J st)"
    proof (rule StateRelHoare.Hoare_conseq_post)
      fix r :: "(unit,unit) CntOrBrk" and st
      assume J: "?J st"
      show "(case r of by_continue a \<Rightarrow> ?I st | by_break b \<Rightarrow> ?J st)"
        using J by (cases r) auto
    next
      show "Hoare ?I body (\<lambda>_. ?J)" by (rule BODY)
    qed
  qed
  show ?thesis
  proof (rule StateRelHoare.Hoare_conseq_pre)
    show "\<And>st. st=initSt \<Longrightarrow> ?I st" by blast
    show "Hoare ?I Dijkstra (\<lambda>_. ?J)" by (rule LOOP)
  qed
qed

end
end

context Dijkstra_Operations
begin

theorem Dijkstra_reachable_visited:
  "Hoare (\<lambda>st. st=initSt) Dijkstra (\<lambda>_ st. reachable_visited st)"
proof -
  let ?Q = "\<lambda>r st. case r of by_continue a \<Rightarrow> True | by_break b \<Rightarrow> reachable_visited st"
  have A: "Hoare ATrue (StateRelMonad.bind (test (\<lambda>st. \<not> unvisited_no_reachable st))
    (\<lambda>_. StateRelMonad.bind select_min_vertex (\<lambda>u.
      StateRelMonad.bind (process_vertex u) (\<lambda>_. StateRelMonad.ret (by_continue ()))))) ?Q"
    by (auto simp: Hoare_def StateRelMonad.bind_def StateRelMonad.ret_def)
  have B: "Hoare ATrue (StateRelMonad.bind (test unvisited_no_reachable) (\<lambda>_. StateRelMonad.ret (by_break ()))) ?Q"
    using break_cond_implies_reachable_visited
    by (auto simp: Hoare_def StateRelMonad.bind_def StateRelMonad.ret_def test_def)
  have BODY: "Hoare ATrue body ?Q" unfolding body_def dictionary_bind_evaluation
    by (rule StateRelHoare.Hoare_choice[OF A B])
  have LOOP: "Hoare ATrue Dijkstra (\<lambda>_ st. reachable_visited st)"
    unfolding Dijkstra_def
    apply (rule StateRelHoare.Hoare_repeat_break[where P="\<lambda>_. ATrue"])
    using BODY by (simp add: ATrue_def split: CntOrBrk.splits)
  show ?thesis
  proof (rule StateRelHoare.Hoare_conseq_pre)
    show "\<And>st. st=initSt \<Longrightarrow> ATrue st" by (simp add: ATrue_def)
    show "Hoare ATrue Dijkstra (\<lambda>_ st. reachable_visited st)" by (rule LOOP)
  qed
qed

end

context Dijkstra_Context
begin
context
  assumes EQ: "\<And>x y. eq_dec x y \<longleftrightarrow> x=y"
begin

theorem Dijkstra_correct:
  "Hoare (\<lambda>st. st=initSt) Dijkstra (\<lambda>_ st. distance_correct st)"
  using Dijkstra_reachable_visited Dijkstra_visited_dist_final[OF EQ]
  unfolding Hoare_def distance_correct_def reachable_visited_def visited_dist_final_def by blast

end
end

end
