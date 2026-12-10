theory Loop_Method_Test
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin

ML \<open>
fun loop_test_const_count name =
  let fun count (Const (n,_)) = if n = name then 1 else 0
        | count (f $ x) = count f + count x
        | count (Abs (_,_,t)) = count t
        | count _ = 0
  in count end;
fun loop_test_shape choice_name while_name untouched prop =
  let
    val body = HOLogic.dest_Trueprop prop;
    val (_, args) = Term.strip_comb body;
    val lhs = hd args;
  in case lhs of
    Const (name,_) $ first $ second =>
      name = choice_name andalso second aconv untouched andalso
      loop_test_const_count @{const_name Monad.bind} first = 2 andalso
      loop_test_const_count while_name first = 1
  | _ => false end;
\<close>

lemma state_first_loop_instance_only:
  fixes c d :: "int \<Rightarrow> bool \<Rightarrow> int \<Rightarrow> bool"
    and b e :: "int \<Rightarrow> unit \<Rightarrow> int \<Rightarrow> bool"
  shows "StateRelBasic.choice (StateRelBasic.while c b) (StateRelBasic.while d e) =
    StateRelBasic.choice (StateRelBasic.while c b) (StateRelBasic.while d e)"
  apply FixpointLib.unfold_loop
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else if Thm.nprems_of st = 1 andalso loop_test_shape
      @{const_name StateRelBasic.choice} @{const_name StateRelBasic.while}
      @{term "StateRelBasic.while d e"} (Thm.term_of (Thm.cprem_of st 1))
    then all_tac st else error "StateRel loop unfolding must freeze the first instance and expand it once"\<close>)
  by (rule refl)

lemma error_first_loop_instance_only:
  fixes c d :: "(int,bool) MonadErr.M" and b e :: "(int,unit) MonadErr.M"
  shows "MonadErrBasic.ProgramPO.equiv
    (MonadErrBasic.choice (MonadErrLoop.while c b) (MonadErrLoop.while d e))
    (MonadErrBasic.choice (MonadErrLoop.while c b) (MonadErrLoop.while d e))"
  apply MonadErrLoop.unfold_loop
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else if Thm.nprems_of st = 1 andalso loop_test_shape
      @{const_name MonadErrBasic.choice} @{const_name MonadErrLoop.while}
      @{term "MonadErrLoop.while d e"} (Thm.term_of (Thm.cprem_of st 1))
    then all_tac st else error "error loop unfolding must freeze the first instance and expand it once"\<close>)
  by (simp add: MonadErrBasic.program_equiv_is_record_equality)

lemma state_named_loop_fact:
  fixes c d :: "int \<Rightarrow> bool \<Rightarrow> int \<Rightarrow> bool"
    and b e :: "int \<Rightarrow> unit \<Rightarrow> int \<Rightarrow> bool"
  assumes H: "StateRelBasic.choice (StateRelBasic.while c b) (StateRelBasic.while d e) =
    StateRelBasic.choice (StateRelBasic.while c b) (StateRelBasic.while d e)" and J: P
  shows P
  apply (FixpointLib.unfold_loop in H)
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else if loop_test_shape @{const_name StateRelBasic.choice} @{const_name StateRelBasic.while}
      @{term "StateRelBasic.while d e"} (Thm.prop_of (Proof_Context.get_thm @{context} "H"))
    then all_tac st else error "selected loop hypothesis was not rewritten as in the source"\<close>)
  by (rule J)

lemma loop_noop_preserves_goal:
  "(n::nat) = n"
  apply FixpointLib.unfold_loop
  apply MonadErrLoop.unfold_loop
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st orelse Thm.nprems_of st = 1 then all_tac st
    else error "loop no-op closed a reflexive source goal"\<close>)
  by (rule refl)

ML \<open>val loop_bound_before = Unsynchronized.ref (NONE : term option)\<close>

lemma bound_loop_parameter_is_a_source_noop:
  fixes b :: "int \<Rightarrow> unit \<Rightarrow> int \<Rightarrow> bool"
  shows "(\<lambda>c. StateRelBasic.while c b) = (\<lambda>c. StateRelBasic.while c b)"
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else (loop_bound_before := SOME (Thm.term_of (Thm.cprem_of st 1)); all_tac st)\<close>)
  apply FixpointLib.unfold_loop
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else if (case !loop_bound_before of NONE => false
      | SOME prior_goal => Thm.term_of (Thm.cprem_of st 1) aconv prior_goal)
    then all_tac st else error "loop unfolding captured a source-bound parameter"\<close>)
  by (rule refl)

lemma state_repeat_instance_includes_initial_value:
  fixes f :: "nat \<Rightarrow> int \<Rightarrow> (nat,bool) CntOrBrk \<Rightarrow> int \<Rightarrow> bool"
  shows "StateRelBasic.choice (StateRelBasic.repeat_break f 0) (StateRelBasic.repeat_break f 1) =
    StateRelBasic.choice (StateRelBasic.repeat_break f 0) (StateRelBasic.repeat_break f 1)"
  apply FixpointLib.unfold_loop
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st else
    let val (lhs, _) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.term_of (Thm.cprem_of st 1)))
    in case lhs of _ $ first $ second =>
      if second aconv @{term "StateRelBasic.repeat_break f 1"} andalso
         loop_test_const_count @{const_name Monad.bind} first = 1
      then all_tac st else error "repeat unfolding ignored the source initial-value argument"
    | _ => error "unexpected repeat unfolding shape" end\<close>)
  by (rule refl)

lemma state_loop_entry_excludes_range:
  fixes f :: "int \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> bool"
  shows "StateRelBasic.range_iter lo hi f a = StateRelBasic.range_iter lo hi f a"
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else (loop_bound_before := SOME (Thm.term_of (Thm.cprem_of st 1)); all_tac st)\<close>)
  apply FixpointLib.unfold_loop
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else if (case !loop_bound_before of NONE => false
      | SOME prior_goal => Thm.term_of (Thm.cprem_of st 1) aconv prior_goal)
    then all_tac st else error "StateRel unfold_loop acquired an extra range rule"\<close>)
  by (rule refl)

lemma error_loop_entry_includes_range:
  fixes f :: "int \<Rightarrow> nat \<Rightarrow> (int,nat) MonadErr.M"
  shows "MonadErrLoop.range_iter lo hi f a = MonadErrLoop.range_iter lo hi f a"
  apply MonadErrLoop.unfold_loop
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st else
    let val (lhs, _) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.term_of (Thm.cprem_of st 1)))
    in if (case Term.head_of lhs of Const (name,_) => name = @{const_name MonadErrBasic.choice} | _ => false) andalso
      loop_test_const_count @{const_name Monad.bind} lhs = 3 andalso
      loop_test_const_count @{const_name MonadErrLoop.range_iter} lhs = 1
    then all_tac st else error "error unfold_loop did not preserve the source range expansion" end\<close>)
  by (rule refl)

end
