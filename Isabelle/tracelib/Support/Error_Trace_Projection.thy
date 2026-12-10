theory Error_Trace_Projection
  imports TraceLoop TraceBasicErr
begin

lemma normal_bind_projection:
  "MonadErr.nrm (MonadErr.bind c f) = StateRelMonad.bind (MonadErr.nrm c) (\<lambda>a. MonadErr.nrm (f a))"
  by (simp add: MonadErr.bind_def MonadErr.nrm_nrm_def StateRelMonad.bind_def)

lemma normal_while_step_projection:
  "MonadErr.nrm (MonadErrLoop.whileP_f cond body W) =
    StateRelBasic.whileP_f cond (MonadErr.nrm body) (MonadErr.nrm W)"
  by (rule ext; rule ext; rule ext)
    (auto simp: MonadErrLoop.whileP_f_def StateRelBasic.whileP_f_def
      MonadErrBasic.choice_def StateRelBasic.choice_def MonadErrBasic.test_def StateRelBasic.test_def
      MonadErr.ret_def StateRelMonad.ret_def MonadErr.bind_def MonadErr.nrm_nrm_def StateRelMonad.bind_def)

lemma normal_while_projection:
  "MonadErr.nrm (MonadErrLoop.whileP cond body) = StateRelBasic.whileP cond (MonadErr.nrm body)"
proof -
  have iter: "MonadErr.nrm (((MonadErrLoop.whileP_f cond body) ^^ n) MonadErrBasic.ProgramPO.bot) =
    ((StateRelBasic.whileP_f cond (MonadErr.nrm body)) ^^ n) Orderings.bot" for n
  proof (induction n)
    case 0 show ?case by (simp add: MonadErrBasic.ProgramPO.bot_def bot_fun_def)
  next
    case (Suc n)
    show ?case by (simp only: funpow.simps comp_apply normal_while_step_projection Suc.IH)
  qed
  show ?thesis
    by (rule ext; rule ext; rule ext)
      (simp only: MonadErrLoop.whileP_def StateRelBasic.whileP_def
        MonadErrLoop.program_Rec_nrm StateRelBasic.program_Rec_native_iff iter)
qed

lemma normal_trackS_projection:
  "MonadErr.nrm TraceBasicErr.trackS = TraceBasic.trackS"
  by (simp add: TraceBasicErr.trackS_def GhostCodeErr.Gupdate_def TraceBasicErr.trackS_f_def
    TraceBasic.trackS_def GhostCode.Gupdate_def TraceBasic.trackS_f_def)

lemma normal_liftG_projection:
  "MonadErr.nrm (GhostCodeErr.liftG body) = GhostCode.liftG (MonadErr.nrm body)"
  by (simp add: GhostCodeErr.liftG_def GhostCode.liftG_def)

lemma normal_snapshot_projection:
  "MonadErr.nrm (MonadErr.bind TraceBasicErr.trackS (\<lambda>_. MonadErrLoop.whileP (\<lambda>(s,_).cond s)
     (MonadErr.bind (GhostCodeErr.liftG body) (\<lambda>_. TraceBasicErr.trackS)))) =
    TraceLoop.snapshot_loop cond (MonadErr.nrm body)"
  by (simp only: normal_bind_projection normal_while_projection normal_trackS_projection
    normal_liftG_projection TraceLoop.snapshot_loop_def)

lemma normal_Hoare_projection:
  "MonadErrHoarePartial.Hoare_nrm P c Q \<longleftrightarrow> StateRelHoare.Hoare P (MonadErr.nrm c) Q"
  unfolding MonadErrHoarePartial.Hoare_nrm_def StateRelHoare.Hoare_def by blast

lemma full_Hoare_from_normal_safe:
  "MonadErrHoarePartial.Hoare_nrm P c Q \<Longrightarrow>
    MonadErrHoare.Hoare MonadErrBasic.ATrue c (\<lambda>_ _. True) \<Longrightarrow>
    MonadErrHoare.Hoare P c Q"
  unfolding MonadErrHoarePartial.Hoare_nrm_def MonadErrHoare.Hoare_def MonadErrBasic.ATrue_def by blast

end
