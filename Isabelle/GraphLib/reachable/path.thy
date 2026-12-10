theory path
  imports graph_basic Graph_Syntax "ListLib.ListInductive" Path_Recursion
begin

context Graph
begin
definition vpath_iff_epath_prop :: "'g \<Rightarrow> 'v list \<Rightarrow> 'e list \<Rightarrow> bool" where
  "vpath_iff_epath_prop g pv pe \<longleftrightarrow>
    length pv = length pe + 1 \<and>
    (\<forall>n u v e. n < length pe \<longrightarrow> rocq_nth_error pe n = Some e \<longrightarrow>
      rocq_nth_error pv n = Some u \<longrightarrow> rocq_nth_error pv (Suc n) = Some v \<longrightarrow>
      step_aux g e u v)"

lemma vpath_iff_epath_length:
  "vpath_iff_epath_prop g pv pe \<Longrightarrow> length pv = length pe + 1"
  by (simp add: vpath_iff_epath_prop_def)

lemma vpath_iff_epath_step:
  "vpath_iff_epath_prop g pv pe \<Longrightarrow> n < length pe \<Longrightarrow> rocq_nth_error pe n = Some e \<Longrightarrow>
    rocq_nth_error pv n = Some u \<Longrightarrow> rocq_nth_error pv (Suc n) = Some v \<Longrightarrow> step_aux g e u v"
  unfolding vpath_iff_epath_prop_def by blast
end

record ('g, 'v, 'e, 'p) path_data =
  path_valid :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
  vertex_in_path :: "'p \<Rightarrow> 'v list"
  head :: "'p \<Rightarrow> 'v"
  tail :: "'p \<Rightarrow> 'v"
  edge_in_path :: "'p \<Rightarrow> 'e list"

locale Path_Operations = Graph pg
  for pg :: "('g, 'v, 'e) graph_data" +
  fixes pd :: "('g, 'v, 'e, 'p) path_data"
begin
abbreviation path_valid where "path_valid \<equiv> path.path_valid pd"
abbreviation vertex_in_path where "vertex_in_path \<equiv> path.vertex_in_path pd"
abbreviation head where "head \<equiv> path.head pd"
abbreviation tail where "tail \<equiv> path.tail pd"
abbreviation edge_in_path where "edge_in_path \<equiv> path.edge_in_path pd"
end

locale Path = Path_Operations pg pd
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data" +
  assumes head_valid: "path_valid g p \<Longrightarrow> Some (head p) = hd_error (vertex_in_path p)"
    and tail_valid: "path_valid g p \<Longrightarrow> Some (tail p) = tl_error (vertex_in_path p)"
    and vpath_iff_epath: "path_valid g p \<Longrightarrow>
      vpath_iff_epath_prop g (vertex_in_path p) (edge_in_path p)"

locale EmptyPath_Operations = Path_Operations pg pd
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data" +
  fixes empty_path :: "'v \<Rightarrow> 'p"

locale EmptyPath = Path pg pd + EmptyPath_Operations pg pd empty_path
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" +
  assumes empty_path_valid: "path_valid g (empty_path v)"
    and empty_path_vertex: "vertex_in_path (empty_path v) = [v]"

locale SinglePath_Operations = Path_Operations pg pd
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data" +
  fixes single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"

locale SinglePath = Path pg pd + SinglePath_Operations pg pd single_path
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p" +
  assumes single_path_valid: "step_aux g e u v \<Longrightarrow> path_valid g (single_path u v e)"
    and single_path_vertex: "vertex_in_path (single_path u v e) = [u, v]"
    and single_path_edge: "edge_in_path (single_path u v e) = [e]"

locale ConcatPath_Operations = Path_Operations pg pd
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data" +
  fixes concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"

locale ConcatPath = Path pg pd + ConcatPath_Operations pg pd concat_path
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p" +
  assumes concat_path_valid: "path_valid g a \<Longrightarrow> path_valid g b \<Longrightarrow>
      tail a = head b \<Longrightarrow> path_valid g (concat_path a b)"
    and concat_path_vertex: "vertex_in_path (concat_path a b) = vertex_in_path a @ tl (vertex_in_path b)"
    and concat_path_edge: "edge_in_path (concat_path a b) = edge_in_path a @ edge_in_path b"

locale PathConstruction_Operations =
  EmptyPath_Operations pg pd empty_path + SinglePath_Operations pg pd single_path +
  ConcatPath_Operations pg pd concat_path
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"

locale PathComposition = SinglePath pg pd single_path + ConcatPath pg pd concat_path
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"

locale PathConstruction = PathConstruction_Operations pg pd empty_path single_path concat_path +
  EmptyPath pg pd empty_path + PathComposition pg pd single_path concat_path
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"

datatype (plugins del: "quickcheck") ('p, 'e, 'v) PathConsView =
    DestructBase1n 'v
  | DestructStep1n 'p 'v 'v 'e

context PathConstruction_Operations
begin
definition path_cons_spec :: "'g \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathConsView \<Rightarrow> bool" where
  "path_cons_spec g p d \<longleftrightarrow> (case d of
    DestructBase1n v \<Rightarrow> p = empty_path v
  | DestructStep1n q u v e \<Rightarrow> path_valid g q \<and> head q = v \<and> step_aux g e u v \<and>
      p = concat_path (single_path u v e) q)"
end

locale Destruct1nPath_Operations = PathConstruction_Operations pg pd empty_path single_path concat_path
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p" +
  fixes destruct_1n_path :: "'g \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathConsView"

locale Destruct1nPath =
  PathConstruction pg pd empty_path single_path concat_path +
  Destruct1nPath_Operations pg pd empty_path single_path concat_path destruct_1n_path
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and destruct_1n_path :: "'g \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathConsView" +
  assumes destruct_1n_spec: "path_valid g p \<Longrightarrow> path_cons_spec g p (destruct_1n_path g p)"

datatype (plugins del: "quickcheck") ('p, 'e, 'v) PathSnocView =
    DestructBasen1 'v
  | DestructStepn1 'p 'v 'v 'e

context PathConstruction_Operations
begin
definition path_snoc_spec :: "'g \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathSnocView \<Rightarrow> bool" where
  "path_snoc_spec g p d \<longleftrightarrow> (case d of
    DestructBasen1 v \<Rightarrow> p = empty_path v
  | DestructStepn1 q u v e \<Rightarrow> path_valid g q \<and> tail q = u \<and> step_aux g e u v \<and>
      p = concat_path q (single_path u v e))"
end

locale Destructn1Path_Operations = PathConstruction_Operations pg pd empty_path single_path concat_path
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p" +
  fixes destruct_n1_path :: "'g \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathSnocView"

locale Destructn1Path =
  EmptyPath pg pd empty_path + SinglePath pg pd single_path + ConcatPath pg pd concat_path +
  Destructn1Path_Operations pg pd empty_path single_path concat_path destruct_n1_path
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and destruct_n1_path :: "'g \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathSnocView" +
  assumes destruct_n1_spec: "path_valid g p \<Longrightarrow> path_snoc_spec g p (destruct_n1_path g p)"

locale PathInd1n_Operations = PathConstruction_Operations pg pd empty_path single_path concat_path
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p" +
  fixes path_ind1n :: "'g \<Rightarrow> ('p \<Rightarrow> 'r set) \<Rightarrow> ('v \<Rightarrow> 'r) \<Rightarrow>
    ('v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> 'r) \<Rightarrow> 'p \<Rightarrow> 'r"

locale PathInd1n =
  EmptyPath pg pd empty_path + SinglePath pg pd single_path + ConcatPath pg pd concat_path +
  PathInd1n_Operations pg pd empty_path single_path concat_path path_ind1n
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and path_ind1n :: "'g \<Rightarrow> ('p \<Rightarrow> 'r set) \<Rightarrow> ('v \<Rightarrow> 'r) \<Rightarrow>
      ('v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> 'r) \<Rightarrow> 'p \<Rightarrow> 'r" +
  assumes path_ind1n_valid:
    "(\<And>v. H1 v \<in> X (empty_path v)) \<Longrightarrow>
    (\<And>u v e q r. step_aux g e u v \<Longrightarrow> path_valid g q \<Longrightarrow> head q = v \<Longrightarrow>
      r \<in> X q \<Longrightarrow> H2 u v e q r \<in> X (concat_path (single_path u v e) q)) \<Longrightarrow>
    path_valid g p \<Longrightarrow> path_ind1n g X H1 H2 p \<in> X p"

locale PathIndn1_Operations = PathConstruction_Operations pg pd empty_path single_path concat_path
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p" +
  fixes path_indn1 :: "'g \<Rightarrow> ('p \<Rightarrow> 'r set) \<Rightarrow> ('v \<Rightarrow> 'r) \<Rightarrow>
    ('v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> 'r) \<Rightarrow> 'p \<Rightarrow> 'r"

locale PathIndn1 =
  EmptyPath pg pd empty_path + SinglePath pg pd single_path + ConcatPath pg pd concat_path +
  PathIndn1_Operations pg pd empty_path single_path concat_path path_indn1
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and path_indn1 :: "'g \<Rightarrow> ('p \<Rightarrow> 'r set) \<Rightarrow> ('v \<Rightarrow> 'r) \<Rightarrow>
      ('v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> 'r) \<Rightarrow> 'p \<Rightarrow> 'r" +
  assumes path_indn1_valid:
    "(\<And>v. H1 v \<in> X (empty_path v)) \<Longrightarrow>
    (\<And>u v e q r. step_aux g e u v \<Longrightarrow> path_valid g q \<Longrightarrow> tail q = u \<Longrightarrow>
      r \<in> X q \<Longrightarrow> H2 u v e q r \<in> X (concat_path q (single_path u v e))) \<Longrightarrow>
    path_valid g p \<Longrightarrow> path_indn1 g X H1 H2 p \<in> X p"

locale PathExtensionality = Path pg pd
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data" +
  assumes path_ext: "path_valid g p1 \<Longrightarrow> path_valid g p2 \<Longrightarrow>
    head p1 = head p2 \<Longrightarrow> edge_in_path p1 = edge_in_path p2 \<Longrightarrow> p1 = p2"

lemma Some_inversion: "Some x = Some y \<Longrightarrow> x = y" by simp
lemma Some_injection: "x = y \<Longrightarrow> Some x = Some y" by simp

context Path
begin
lemma path_valid_vertex_not_nil:
  assumes H: "path_valid g p"
  shows "vertex_in_path p \<noteq> []"
proof -
  have "length (vertex_in_path p) = length (edge_in_path p) + 1"
    using vpath_iff_epath[OF H] unfolding vpath_iff_epath_prop_def by blast
  then show ?thesis by auto
qed
end

context EmptyPath
begin
lemma empty_path_edge: "edge_in_path (empty_path v) = []"
  using vpath_iff_epath[OF empty_path_valid, of g v]
  by (simp add: vpath_iff_epath_prop_def empty_path_vertex)

lemma isabelle_empty_head: "head (empty_path v) = v"
  using head_valid[OF empty_path_valid, of v]
  by (simp add: empty_path_vertex)

lemma isabelle_empty_tail: "tail (empty_path v) = v"
  using tail_valid[OF empty_path_valid, of v]
  by (simp add: empty_path_vertex tl_error_def)
end

fun rec_cons_view :: "('p, 'e, 'v) PathConsView \<Rightarrow> ('p, 'v, 'e) Path_Recursion.view" where
  "rec_cons_view (DestructBase1n v) = Path_Recursion.Base v"
| "rec_cons_view (DestructStep1n q u v e) = Path_Recursion.Next q u v e"

fun rec_snoc_view :: "('p, 'e, 'v) PathSnocView \<Rightarrow> ('p, 'v, 'e) Path_Recursion.view" where
  "rec_snoc_view (DestructBasen1 v) = Path_Recursion.Base v"
| "rec_snoc_view (DestructStepn1 q u v e) = Path_Recursion.Next q u v e"

context Destruct1nPath_Operations
begin
definition Destruct1n2PathInd1n where
  "Destruct1n2PathInd1n g X H1 H2 p = the
    (recursion_operations.recurse (\<lambda>q. rec_cons_view (destruct_1n_path g q))
      (\<lambda>q. length (edge_in_path q)) H1 (\<lambda>q u v e r. H2 u v e q r) p)"
end

context Destruct1nPath
begin
lemma Destruct1n2PathInd1n_valid:
  "PathInd1n pg pd empty_path single_path concat_path Destruct1n2PathInd1n"
proof
  fix g X H1 H2 p
  assume B: "\<And>v. H1 v \<in> X (empty_path v)"
    and S: "\<And>u v e q r. step_aux g e u v \<Longrightarrow> path_valid g q \<Longrightarrow> head q = v \<Longrightarrow>
      r \<in> X q \<Longrightarrow> H2 u v e q r \<in> X (concat_path (single_path u v e) q)"
    and V: "path_valid g p"
  interpret D: decomposition "\<lambda>q. rec_cons_view (destruct_1n_path g q)"
    "\<lambda>q. length (edge_in_path q)" "path_valid g" empty_path
    "\<lambda>q u v e. concat_path (single_path u v e) q"
    "\<lambda>q u v e. head q = v \<and> step_aux g e u v"
  proof
    fix q
    assume "path_valid g q"
    then show "case rec_cons_view (destruct_1n_path g q) of
      Path_Recursion.Base v \<Rightarrow> q = empty_path v
    | Path_Recursion.Next r u v e \<Rightarrow> path_valid g r \<and> (head r = v \<and> step_aux g e u v) \<and>
        q = concat_path (single_path u v e) r"
      using destruct_1n_spec[of g q]
      by (cases "destruct_1n_path g q") (auto simp: path_cons_spec_def)
  next
    fix q r u v e
    assume VQ: "path_valid g q" and C: "rec_cons_view (destruct_1n_path g q) = Path_Recursion.Next r u v e"
    have "q = concat_path (single_path u v e) r"
      using destruct_1n_spec[OF VQ] C
      by (cases "destruct_1n_path g q") (auto simp: path_cons_spec_def)
    then show "length (edge_in_path r) < length (edge_in_path q)"
      by (simp add: concat_path_edge single_path_edge)
  qed
  obtain r where R: "D.recurse H1 (\<lambda>q u v e r. H2 u v e q r) p = Some r" "r \<in> X p"
    using D.recurse_fibre[where X=X and base=H1 and step="\<lambda>q u v e r. H2 u v e q r" and p=p]
      B S V by blast
  show "Destruct1n2PathInd1n g X H1 H2 p \<in> X p"
    using R unfolding Destruct1n2PathInd1n_def by simp
qed
end

context Destructn1Path_Operations
begin
definition Destructn12PathIndn1 where
  "Destructn12PathIndn1 g X H1 H2 p = the
    (recursion_operations.recurse (\<lambda>q. rec_snoc_view (destruct_n1_path g q))
      (\<lambda>q. length (edge_in_path q)) H1 (\<lambda>q u v e r. H2 u v e q r) p)"
end

context Destructn1Path
begin
lemma Destructn12PathIndn1_valid:
  "PathIndn1 pg pd empty_path single_path concat_path Destructn12PathIndn1"
proof
  fix g X H1 H2 p
  assume B: "\<And>v. H1 v \<in> X (empty_path v)"
    and S: "\<And>u v e q r. step_aux g e u v \<Longrightarrow> path_valid g q \<Longrightarrow> tail q = u \<Longrightarrow>
      r \<in> X q \<Longrightarrow> H2 u v e q r \<in> X (concat_path q (single_path u v e))"
    and V: "path_valid g p"
  interpret D: decomposition "\<lambda>q. rec_snoc_view (destruct_n1_path g q)"
    "\<lambda>q. length (edge_in_path q)" "path_valid g" empty_path
    "\<lambda>q u v e. concat_path q (single_path u v e)"
    "\<lambda>q u v e. tail q = u \<and> step_aux g e u v"
  proof
    fix q
    assume "path_valid g q"
    then show "case rec_snoc_view (destruct_n1_path g q) of
      Path_Recursion.Base v \<Rightarrow> q = empty_path v
    | Path_Recursion.Next r u v e \<Rightarrow> path_valid g r \<and> (tail r = u \<and> step_aux g e u v) \<and>
        q = concat_path r (single_path u v e)"
      using destruct_n1_spec[of g q]
      by (cases "destruct_n1_path g q") (auto simp: path_snoc_spec_def)
  next
    fix q r u v e
    assume VQ: "path_valid g q" and C: "rec_snoc_view (destruct_n1_path g q) = Path_Recursion.Next r u v e"
    have "q = concat_path r (single_path u v e)"
      using destruct_n1_spec[OF VQ] C
      by (cases "destruct_n1_path g q") (auto simp: path_snoc_spec_def)
    then show "length (edge_in_path r) < length (edge_in_path q)"
      by (simp add: concat_path_edge single_path_edge)
  qed
  obtain r where R: "D.recurse H1 (\<lambda>q u v e r. H2 u v e q r) p = Some r" "r \<in> X p"
    using D.recurse_fibre[where X=X and base=H1 and step="\<lambda>q u v e r. H2 u v e q r" and p=p]
      B S V by blast
  show "Destructn12PathIndn1 g X H1 H2 p \<in> X p"
    using R unfolding Destructn12PathIndn1_def by simp
qed
end

locale PathInd1n_Cons_Operations = PathInd1n_Operations pg pd empty_path single_path concat_path path_ind1n
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and path_ind1n :: "'g \<Rightarrow> ('p \<Rightarrow> ('p, 'e, 'v) PathConsView set) \<Rightarrow>
      ('v \<Rightarrow> ('p, 'e, 'v) PathConsView) \<Rightarrow>
      ('v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathConsView \<Rightarrow>
        ('p, 'e, 'v) PathConsView) \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathConsView"

context PathInd1n_Cons_Operations
begin
definition build_1npath_via_ind1n :: "'g \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathConsView" where
  "build_1npath_via_ind1n g p =
    path_ind1n g (\<lambda>p. {d. path_cons_spec g p d}) DestructBase1n
      (\<lambda>u v e q _. DestructStep1n q u v e) p"

definition PathInd1n2Destruct1nPath where
  "PathInd1n2Destruct1nPath = build_1npath_via_ind1n"
end

locale PathInd1n_Cons = PathInd1n_Cons_Operations pg pd empty_path single_path concat_path path_ind1n +
  PathInd1n pg pd empty_path single_path concat_path path_ind1n
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and path_ind1n :: "'g \<Rightarrow> ('p \<Rightarrow> ('p, 'e, 'v) PathConsView set) \<Rightarrow>
      ('v \<Rightarrow> ('p, 'e, 'v) PathConsView) \<Rightarrow>
      ('v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathConsView \<Rightarrow>
        ('p, 'e, 'v) PathConsView) \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathConsView"

context PathInd1n_Cons
begin
lemma build_1npath_via_ind1n_valid:
  assumes V: "path_valid g p"
  shows "path_cons_spec g p (build_1npath_via_ind1n g p)"
proof -
  have "path_ind1n g (\<lambda>p. {d. path_cons_spec g p d}) DestructBase1n
    (\<lambda>u v e q _. DestructStep1n q u v e) p \<in> {d. path_cons_spec g p d}"
    by (rule path_ind1n_valid; auto simp: path_cons_spec_def intro: V)
  then show ?thesis unfolding build_1npath_via_ind1n_def by simp
qed

lemma PathInd1n2Destruct1nPath_valid:
  "Destruct1nPath pg pd empty_path single_path concat_path PathInd1n2Destruct1nPath"
  by unfold_locales (simp add: PathInd1n2Destruct1nPath_def build_1npath_via_ind1n_valid)
end

locale PathIndn1_Snoc_Operations = PathIndn1_Operations pg pd empty_path single_path concat_path path_indn1
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and path_indn1 :: "'g \<Rightarrow> ('p \<Rightarrow> ('p, 'e, 'v) PathSnocView set) \<Rightarrow>
      ('v \<Rightarrow> ('p, 'e, 'v) PathSnocView) \<Rightarrow>
      ('v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathSnocView \<Rightarrow>
        ('p, 'e, 'v) PathSnocView) \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathSnocView"

context PathIndn1_Snoc_Operations
begin
definition build_n1path_via_indn1 :: "'g \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathSnocView" where
  "build_n1path_via_indn1 g p =
    path_indn1 g (\<lambda>p. {d. path_snoc_spec g p d}) DestructBasen1
      (\<lambda>u v e q _. DestructStepn1 q u v e) p"

definition PathIndn12Destructn1Path where
  "PathIndn12Destructn1Path = build_n1path_via_indn1"
end

locale PathIndn1_Snoc = PathIndn1_Snoc_Operations pg pd empty_path single_path concat_path path_indn1 +
  PathIndn1 pg pd empty_path single_path concat_path path_indn1
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and path_indn1 :: "'g \<Rightarrow> ('p \<Rightarrow> ('p, 'e, 'v) PathSnocView set) \<Rightarrow>
      ('v \<Rightarrow> ('p, 'e, 'v) PathSnocView) \<Rightarrow>
      ('v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathSnocView \<Rightarrow>
        ('p, 'e, 'v) PathSnocView) \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathSnocView"

context PathIndn1_Snoc
begin
lemma build_n1path_via_indn1_valid:
  assumes V: "path_valid g p"
  shows "path_snoc_spec g p (build_n1path_via_indn1 g p)"
proof -
  have "path_indn1 g (\<lambda>p. {d. path_snoc_spec g p d}) DestructBasen1
    (\<lambda>u v e q _. DestructStepn1 q u v e) p \<in> {d. path_snoc_spec g p d}"
    by (rule path_indn1_valid; auto simp: path_snoc_spec_def intro: V)
  then show ?thesis unfolding build_n1path_via_indn1_def by simp
qed

lemma PathIndn12Destructn1Path_valid:
  "Destructn1Path pg pd empty_path single_path concat_path PathIndn12Destructn1Path"
  by unfold_locales (simp add: PathIndn12Destructn1Path_def build_n1path_via_indn1_valid)
end

context ConcatPath
begin

lemma path_concat_head_elim:
  assumes A: "path_valid g a" and B: "path_valid g b" and C: "tail a = head b"
  shows "head (concat_path a b) = head a"
proof -
  have V: "path_valid g (concat_path a b)" by (rule concat_path_valid[OF A B C])
  have N: "vertex_in_path a \<noteq> []" by (rule path_valid_vertex_not_nil[OF A])
  show ?thesis using head_valid[OF V] head_valid[OF A] N
    by (cases "vertex_in_path a") (auto simp: concat_path_vertex)
qed

lemma path_concat_tail_elim:
  assumes A: "path_valid g a" and B: "path_valid g b" and C: "tail a = head b"
  shows "tail (concat_path a b) = tail b"
proof -
  have V: "path_valid g (concat_path a b)" by (rule concat_path_valid[OF A B C])
  have NA: "vertex_in_path a \<noteq> []" by (rule path_valid_vertex_not_nil[OF A])
  have NB: "vertex_in_path b \<noteq> []" by (rule path_valid_vertex_not_nil[OF B])
  have E: "tl_error (vertex_in_path a) = hd_error (vertex_in_path b)"
    using tail_valid[OF A] head_valid[OF B] C by simp
  have T: "tl_error (vertex_in_path a @ tl (vertex_in_path b)) = tl_error (vertex_in_path b)"
    using tl_error_app_skipn_connected[OF NA NB E] by (simp add: drop_Suc)
  show ?thesis using tail_valid[OF V] tail_valid[OF B] T
    by (metis concat_path_vertex option.inject)
qed

context
  assumes EXT: "PathExtensionality pg pd"
begin
interpretation EXT: PathExtensionality pg pd by fact

lemma path_concat_assoc:
  assumes A: "path_valid g a" and B: "path_valid g b" and C: "path_valid g c"
    and AB: "tail a = head b" and BC: "tail b = head c"
  shows "concat_path (concat_path a b) c = concat_path a (concat_path b c)"
proof -
  have VAB: "path_valid g (concat_path a b)" by (rule concat_path_valid[OF A B AB])
  have VBC: "path_valid g (concat_path b c)" by (rule concat_path_valid[OF B C BC])
  have L: "path_valid g (concat_path (concat_path a b) c)"
    using path_concat_tail_elim[OF A B AB] BC by (intro concat_path_valid[OF VAB C]) simp
  have R: "path_valid g (concat_path a (concat_path b c))"
    using path_concat_head_elim[OF B C BC] AB by (intro concat_path_valid[OF A VBC]) simp
  show ?thesis
    by (rule EXT.path_ext[OF L R])
      (simp_all add: path_concat_head_elim[OF VAB C] path_concat_head_elim[OF A B]
        path_concat_head_elim[OF A VBC] path_concat_head_elim[OF B C]
        path_concat_tail_elim[OF A B] AB BC concat_path_edge append_assoc)
qed

context
  fixes empty_path :: "'v \<Rightarrow> 'p"
  assumes EP: "EmptyPath pg pd empty_path"
begin
interpretation EP: EmptyPath pg pd empty_path by fact

lemma path_concat_id_l:
  assumes V: "path_valid g p"
  shows "concat_path (empty_path (head p)) p = p"
proof -
  have A: "path_valid g (empty_path (head p))" by (rule EP.empty_path_valid)
  have C: "tail (empty_path (head p)) = head p" by (rule EP.isabelle_empty_tail)
  have VP: "path_valid g (concat_path (empty_path (head p)) p)"
    by (rule concat_path_valid[OF A V C])
  show ?thesis by (rule EXT.path_ext[OF VP V])
    (simp_all add: path_concat_head_elim[OF A V C] EP.isabelle_empty_head concat_path_edge EP.empty_path_edge)
qed

lemma path_concat_id_r:
  assumes V: "path_valid g p"
  shows "concat_path p (empty_path (tail p)) = p"
proof -
  have A: "path_valid g (empty_path (tail p))" by (rule EP.empty_path_valid)
  have C: "tail p = head (empty_path (tail p))" by (simp add: EP.isabelle_empty_head)
  have VP: "path_valid g (concat_path p (empty_path (tail p)))"
    by (rule concat_path_valid[OF V A C])
  show ?thesis by (rule EXT.path_ext[OF VP V])
    (simp_all add: path_concat_head_elim[OF V A C] concat_path_edge EP.empty_path_edge)
qed

end
end
end

context PathConstruction_Operations
begin
definition snoc_from_cons_step where
  "snoc_from_cons_step u v e q d = (case d of
    DestructBasen1 w \<Rightarrow> DestructStepn1 (empty_path u) u v e
  | DestructStepn1 r a b f \<Rightarrow> DestructStepn1 (concat_path (single_path u v e) r) a b f)"

definition cons_from_snoc_step where
  "cons_from_snoc_step u v e q d = (case d of
    DestructBase1n w \<Rightarrow> DestructStep1n (empty_path v) u v e
  | DestructStep1n r a b f \<Rightarrow> DestructStep1n (concat_path r (single_path u v e)) a b f)"
end

context SinglePath
begin
lemma isabelle_single_head:
  assumes S: "step_aux g e u v"
  shows "head (single_path u v e) = u"
  using head_valid[OF single_path_valid[OF S]] by (simp add: single_path_vertex)

lemma isabelle_single_tail:
  assumes S: "step_aux g e u v"
  shows "tail (single_path u v e) = v"
  using tail_valid[OF single_path_valid[OF S]] by (simp add: single_path_vertex tl_error_def)
end

context PathConstruction
begin
context
  assumes EXT: "PathExtensionality pg pd"
begin

lemma isabelle_snoc_from_cons_step_valid:
  assumes S: "step_aux g e u v" and V: "path_valid g q" and H: "head q = v"
    and D: "path_snoc_spec g q d"
  shows "path_snoc_spec g (concat_path (single_path u v e) q) (snoc_from_cons_step u v e q d)"
proof -
  have EP: "EmptyPath pg pd empty_path" by intro_locales
  have VS: "path_valid g (single_path u v e)" by (rule single_path_valid[OF S])
  have HS: "head (single_path u v e) = u" by (rule isabelle_single_head[OF S])
  have TS: "tail (single_path u v e) = v" by (rule isabelle_single_tail[OF S])
  show ?thesis
  proof (cases d)
    case (DestructBasen1 w)
    have Q: "q = empty_path w" using D DestructBasen1 by (simp add: path_snoc_spec_def)
    have W: "w = v" using H Q isabelle_empty_head by simp
    have L: "concat_path (single_path u v e) q = single_path u v e"
      using path_concat_id_r[OF EXT EP VS] Q W TS by simp
    have R: "concat_path (empty_path u) (single_path u v e) = single_path u v e"
      using path_concat_id_l[OF EXT EP VS] HS by simp
    show ?thesis using DestructBasen1 L R S
      by (simp add: snoc_from_cons_step_def path_snoc_spec_def empty_path_valid isabelle_empty_tail)
  next
    case (DestructStepn1 r a b f)
    have VR: "path_valid g r" and TR: "tail r = a" and F: "step_aux g f a b"
      and Q: "q = concat_path r (single_path a b f)"
      using D DestructStepn1 by (auto simp: path_snoc_spec_def)
    have VF: "path_valid g (single_path a b f)" by (rule single_path_valid[OF F])
    have CF: "tail r = head (single_path a b f)" using TR isabelle_single_head[OF F] by simp
    have HR: "head r = v" using H Q path_concat_head_elim[OF VR VF CF] by simp
    have CR: "tail (single_path u v e) = head r" using TS HR by simp
    have VP: "path_valid g (concat_path (single_path u v e) r)"
      by (rule concat_path_valid[OF VS VR CR])
    have TP: "tail (concat_path (single_path u v e) r) = a"
      using path_concat_tail_elim[OF VS VR CR] TR by simp
    have E: "concat_path (single_path u v e) q =
      concat_path (concat_path (single_path u v e) r) (single_path a b f)"
      using path_concat_assoc[OF EXT VS VR VF CR CF] Q by simp
    show ?thesis using DestructStepn1 VP TP F E
      by (simp add: snoc_from_cons_step_def path_snoc_spec_def)
  qed
qed

lemma isabelle_cons_from_snoc_step_valid:
  assumes S: "step_aux g e u v" and V: "path_valid g q" and T: "tail q = u"
    and D: "path_cons_spec g q d"
  shows "path_cons_spec g (concat_path q (single_path u v e)) (cons_from_snoc_step u v e q d)"
proof -
  have EP: "EmptyPath pg pd empty_path" by intro_locales
  have VS: "path_valid g (single_path u v e)" by (rule single_path_valid[OF S])
  have HS: "head (single_path u v e) = u" by (rule isabelle_single_head[OF S])
  have TS: "tail (single_path u v e) = v" by (rule isabelle_single_tail[OF S])
  show ?thesis
  proof (cases d)
    case (DestructBase1n w)
    have Q: "q = empty_path w" using D DestructBase1n by (simp add: path_cons_spec_def)
    have W: "w = u" using T Q isabelle_empty_tail by simp
    have L: "concat_path q (single_path u v e) = single_path u v e"
      using path_concat_id_l[OF EXT EP VS] Q W HS by simp
    have R: "concat_path (single_path u v e) (empty_path v) = single_path u v e"
      using path_concat_id_r[OF EXT EP VS] TS by simp
    show ?thesis using DestructBase1n L R S
      by (simp add: cons_from_snoc_step_def path_cons_spec_def empty_path_valid isabelle_empty_head)
  next
    case (DestructStep1n r a b f)
    have VR: "path_valid g r" and HR: "head r = b" and F: "step_aux g f a b"
      and Q: "q = concat_path (single_path a b f) r"
      using D DestructStep1n by (auto simp: path_cons_spec_def)
    have VF: "path_valid g (single_path a b f)" by (rule single_path_valid[OF F])
    have CF: "tail (single_path a b f) = head r" using HR isabelle_single_tail[OF F] by simp
    have TR: "tail r = u" using T Q path_concat_tail_elim[OF VF VR CF] by simp
    have CR: "tail r = head (single_path u v e)" using TR HS by simp
    have VP: "path_valid g (concat_path r (single_path u v e))"
      by (rule concat_path_valid[OF VR VS CR])
    have HP: "head (concat_path r (single_path u v e)) = b"
      using path_concat_head_elim[OF VR VS CR] HR by simp
    have E: "concat_path q (single_path u v e) =
      concat_path (single_path a b f) (concat_path r (single_path u v e))"
      using path_concat_assoc[OF EXT VF VR VS CF CR] Q by simp
    show ?thesis using DestructStep1n VP HP F E
      by (simp add: cons_from_snoc_step_def path_cons_spec_def)
  qed
qed

end
end


locale PathInd1n_Snoc_Operations = PathInd1n_Operations pg pd empty_path single_path concat_path path_ind1n
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and path_ind1n :: "'g \<Rightarrow> ('p \<Rightarrow> ('p, 'e, 'v) PathSnocView set) \<Rightarrow>
      ('v \<Rightarrow> ('p, 'e, 'v) PathSnocView) \<Rightarrow>
      ('v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathSnocView \<Rightarrow>
        ('p, 'e, 'v) PathSnocView) \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathSnocView"


context PathInd1n_Snoc_Operations
begin
definition build_n1path_via_ind1n where
  "build_n1path_via_ind1n g p =
    path_ind1n g (%p. {d. path_snoc_spec g p d}) DestructBasen1 snoc_from_cons_step p"

definition PathInd1n2Destructn1Path where
  "PathInd1n2Destructn1Path = build_n1path_via_ind1n"
end
locale PathInd1n_Snoc = PathInd1n_Snoc_Operations pg pd empty_path single_path concat_path path_ind1n +
  PathInd1n pg pd empty_path single_path concat_path path_ind1n
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and path_ind1n :: "'g \<Rightarrow> ('p \<Rightarrow> ('p, 'e, 'v) PathSnocView set) \<Rightarrow>
      ('v \<Rightarrow> ('p, 'e, 'v) PathSnocView) \<Rightarrow>
      ('v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathSnocView \<Rightarrow>
        ('p, 'e, 'v) PathSnocView) \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathSnocView"


context PathInd1n_Snoc
begin
context
  assumes EXT: "PathExtensionality pg pd"
begin
interpretation PC: PathConstruction pg pd empty_path single_path concat_path by intro_locales

lemma build_n1path_via_ind1n_valid:
  assumes V: "path_valid g p"
  shows "path_snoc_spec g p (build_n1path_via_ind1n g p)"
proof -
  have "path_ind1n g (%p. {d. path_snoc_spec g p d}) DestructBasen1 snoc_from_cons_step p
    : {d. path_snoc_spec g p d}"
  proof (rule path_ind1n_valid)
    fix v
    show "DestructBasen1 v : {d. path_snoc_spec g (empty_path v) d}"
      by (simp add: path_snoc_spec_def)
  next
    fix u v e q r
    assume S: "step_aux g e u v" and Q: "path_valid g q" and H: "head q = v"
      and R: "r : {d. path_snoc_spec g q d}"
    show "snoc_from_cons_step u v e q r :
      {d. path_snoc_spec g (concat_path (single_path u v e) q) d}"
      using PC.isabelle_snoc_from_cons_step_valid[OF EXT S Q H] R by simp
  next
    show "path_valid g p" by (rule V)
  qed
  then show ?thesis unfolding build_n1path_via_ind1n_def by simp
qed

lemma PathInd1n2Destructn1Path_valid:
  "Destructn1Path pg pd empty_path single_path concat_path PathInd1n2Destructn1Path"
  by unfold_locales (simp add: PathInd1n2Destructn1Path_def build_n1path_via_ind1n_valid)
end
end

locale PathIndn1_Cons_Operations = PathIndn1_Operations pg pd empty_path single_path concat_path path_indn1
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and path_indn1 :: "'g \<Rightarrow> ('p \<Rightarrow> ('p, 'e, 'v) PathConsView set) \<Rightarrow>
      ('v \<Rightarrow> ('p, 'e, 'v) PathConsView) \<Rightarrow>
      ('v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathConsView \<Rightarrow>
        ('p, 'e, 'v) PathConsView) \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathConsView"


context PathIndn1_Cons_Operations
begin
definition build_1npath_via_indn1 where
  "build_1npath_via_indn1 g p =
    path_indn1 g (%p. {d. path_cons_spec g p d}) DestructBase1n cons_from_snoc_step p"

definition PathIndn12Destruct1nPath where
  "PathIndn12Destruct1nPath = build_1npath_via_indn1"
end
locale PathIndn1_Cons = PathIndn1_Cons_Operations pg pd empty_path single_path concat_path path_indn1 +
  PathIndn1 pg pd empty_path single_path concat_path path_indn1
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and path_indn1 :: "'g \<Rightarrow> ('p \<Rightarrow> ('p, 'e, 'v) PathConsView set) \<Rightarrow>
      ('v \<Rightarrow> ('p, 'e, 'v) PathConsView) \<Rightarrow>
      ('v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathConsView \<Rightarrow>
        ('p, 'e, 'v) PathConsView) \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathConsView"


context PathIndn1_Cons
begin
context
  assumes EXT: "PathExtensionality pg pd"
begin
interpretation PC: PathConstruction pg pd empty_path single_path concat_path by intro_locales

lemma build_1npath_via_indn1_valid:
  assumes V: "path_valid g p"
  shows "path_cons_spec g p (build_1npath_via_indn1 g p)"
proof -
  have "path_indn1 g (%p. {d. path_cons_spec g p d}) DestructBase1n cons_from_snoc_step p
    : {d. path_cons_spec g p d}"
  proof (rule path_indn1_valid)
    fix v
    show "DestructBase1n v : {d. path_cons_spec g (empty_path v) d}"
      by (simp add: path_cons_spec_def)
  next
    fix u v e q r
    assume S: "step_aux g e u v" and Q: "path_valid g q" and T: "tail q = u"
      and R: "r : {d. path_cons_spec g q d}"
    show "cons_from_snoc_step u v e q r :
      {d. path_cons_spec g (concat_path q (single_path u v e)) d}"
      using PC.isabelle_cons_from_snoc_step_valid[OF EXT S Q T] R by simp
  next
    show "path_valid g p" by (rule V)
  qed
  then show ?thesis unfolding build_1npath_via_indn1_def by simp
qed

lemma PathIndn12Destruct1nPath_valid:
  "Destruct1nPath pg pd empty_path single_path concat_path PathIndn12Destruct1nPath"
  by unfold_locales (simp add: PathIndn12Destruct1nPath_def build_1npath_via_indn1_valid)
end
end

end
