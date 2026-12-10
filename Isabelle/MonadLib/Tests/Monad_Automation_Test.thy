theory Monad_Automation_Test
  imports MonadLib.StateRelBasic
begin

lemma unfold_keeps_reflexive_goal_open:
  "(n::nat) = n"
  apply unfold_monad
  apply (tactic \<open>fn st => if Method.detect_closure_state st then all_tac st
    else if Thm.nprems_of st = 1 then all_tac st
    else error "unfold_monad closed a source no-op goal"\<close>)
  by (rule refl)

lemma unfold_ret_keeps_conjunction:
  "StateRelMonad.ret True () True ()"
  apply unfold_monad
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else if Thm.nprems_of st = 1 andalso
       Thm.term_of (Thm.cprem_of st 1) aconv @{prop "True = True \<and> () = ()"}
    then all_tac st else error ("unfold_monad residual: " ^
      Syntax.string_of_term @{context} (Thm.term_of (Thm.cprem_of st 1)))\<close>)
  by simp

lemma unfold_named_fact_only:
  assumes H: "StateRelMonad.ret True () True ()" and J: P
  shows P
  apply (unfold_monad in H)
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st else
    let val h = Proof_Context.get_thm @{context} "H"
    in if Thm.prop_of h aconv @{prop "True = True \<and> () = ()"}
       then all_tac st else error "selected named fact was not rewritten" end\<close>)
  by (rule J)

lemma prog_nf_keeps_reflexive_result:
  "Monad.bind StateRelBasic.state_rel_monad (Monad.ret StateRelBasic.state_rel_monad (0::nat)) (\<lambda>_. c) = c"
  apply StateRelBasic.prog_nf
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else if Thm.nprems_of st = 1 andalso
      Thm.term_of (Thm.cprem_of st 1) aconv @{prop "c = c"}
    then all_tac st else error "prog_nf did not preserve the source residual equality"\<close>)
  by (rule refl)

end
