theory RelsDomain_Test
  imports SetsClass.RelsDomain
begin

context RELS_Closure
begin

lemma nsteps_boundary_shapes:
  "nsteps x 0 = id \<and> nsteps x 1 = concat x id"
  by simp

lemma nsteps_prime_direction:
  "nsteps' x (Suc (Suc 0)) = concat (concat id x) x"
  by simp

end

lemma stream_prefix_empty: "StreamConn.stream_app [] s = s"
  by (rule StreamConn.stream_app_nil_l)

lemma listconn_msteps_source_equation:
  "ListConn.msteps = RELS_Closure.clos_refl_trans
    (trace_concat (@)) (trace_id []) trace_indexed_union ListConn.X"
  by (simp only: ListConn.msteps_def)

lemma listconn_msteps_empty_trace: "ListConn.msteps s [] s"
proof -
  interpret L: Trace_Accumulator "(@)" "[]" by standard simp_all
  have "L.Trace_RELS_Closure.nsteps ListConn.X 0 s [] s"
    by (simp add: trace_id_def)
  then show ?thesis
    unfolding ListConn.msteps_def L.Trace_RELS_Closure.clos_refl_trans_def
      trace_indexed_union_def by blast
qed

end
