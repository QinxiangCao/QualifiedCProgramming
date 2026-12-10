theory Ghost_Method_Test
  imports TraceLib.TraceBasic
begin

lemma lifting_method: "Gequiv c (liftG c)"
  by Gequiv_auto

lemma bind_lifting_method:
  "Gequiv (StateRelMonad.bind c f) (StateRelMonad.bind (liftG c) (\<lambda>a. liftG (f a)))"
  by Gequiv_auto

lemma tagged_before_after_method:
  "Gequiv (c::('s,unit) program)
    (StateRelMonad.bind (track before) (\<lambda>_. StateRelMonad.bind (liftG c) (\<lambda>_.track after)))"
  by Gequiv_autoT

lemma state_before_after_method:
  "Gequiv (c::('s,unit) program)
    (StateRelMonad.bind trackS (\<lambda>_. StateRelMonad.bind (liftG c) (\<lambda>_.trackS)))"
  by Gequiv_autoTS

lemma wrong_goal_rejected: True
  apply (fails \<open>Gequiv_auto\<close>)
  by simp

lemma pair_state_method:
  assumes H: "\<And>s g. P (s,g) \<Longrightarrow> Hoare (\<lambda>x. x=(s,g)) c Q"
  shows "Hoare P (c::('s\<times>'g,'a) program) Q"
  apply intro_state_pair
  apply (rule H)
  by assumption

lemma ghost_return_method:
  "Hoare (\<lambda>st. st=(s,g)) (StateRelMonad.ret ()) (\<lambda>_ st. st=(s,g))"
  by hoare_auto_G

lemma ghost_lift_bind_method:
  "Hoare (\<lambda>st. st=(s,g))
    (StateRelMonad.bind (liftG (StateRelBasic.get (\<lambda>s a. a=()))) (\<lambda>_. StateRelMonad.ret ()))
    (\<lambda>_ st. st=(s,g))"
  by hoare_auto_G

lemma ghost_wrong_goal_rejected: True
  apply (fails \<open>hoare_auto_G\<close>)
  by simp

end
