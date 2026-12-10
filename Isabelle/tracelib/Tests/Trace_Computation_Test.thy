theory Trace_Computation_Test
  imports TraceLib.TraceLib TraceLib.TraceLibErr
begin

lemma chosen_decision_controls_update:
  "EqDec_Operations.t_set \<lparr>eq_dec=\<lambda>(_::nat) _. False\<rparr> m k v k = m k"
  "EqDec_Operations.t_set \<lparr>eq_dec=\<lambda>(_::nat) _. True\<rparr> m k v j = v"
  by (simp_all add: EqDec_Operations.t_set_def)

lemma tracking_appends_in_order:
  "TraceBasic.track_f (t::nat) (s::int) [(u,r)] [(u,r),(t,s)]"
  "\<not> TraceBasic.track_f (1::nat) (2::int) [(0,0)] [(1,2),(0,0)]"
  by (simp_all add: TraceBasic.track_f_def)

lemma ghost_update_preserves_original_state:
  "\<not> GhostCode.Gupdate (\<lambda>(_::int) (_::nat) _.True) (0,0) () (1,0)"
  by (simp add: GhostCode.Gupdate_def)

lemma error_equivalence_observes_errors:
  "\<not> GhostCodeErr.Gequiv
    (\<lparr>MonadErr.M.nrm=\<lambda>(_::int) (_::unit) _.False, MonadErr.M.err=\<lambda>_.False\<rparr>)
    (\<lparr>MonadErr.M.nrm=\<lambda>(_::int\<times>nat) (_::unit) _.False, MonadErr.M.err=\<lambda>_.True\<rparr>)"
  by (simp add: GhostCodeErr.Gequiv_def)

lemma recursive_call_records_entry_then_exit:
  "TraceRecur_Operations.trace_call (\<lambda>W (_::unit). StateRelMonad.ret ()) ()
    ((s::int),[]) () (s,[(TraceRecur.In (),s),(TraceRecur.Out (),s)])"
  unfolding TraceRecur_Operations.trace_call_def StateRelBasic.function_Rec_native_iff
  apply (rule exI[where x="Suc 0"])
  by (simp add: TraceRecur_Operations.trace_call_f_def StateRelMonad.bind_def StateRelMonad.ret_def
      TraceBasic.track_def GhostCode.Gupdate_def TraceBasic.track_f_def)

end
