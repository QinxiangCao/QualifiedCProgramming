theory CommonTactics
  imports Trace_MapLib MonadLib.StateRelHoare Trace_Common_Support Trace_Fixedpoint_Properties
begin

ML_file "Support/Trace_Map_Methods.ML"

method_setup my_destruct = \<open>Scan.lift Args.name >> Trace_Common_Methods.my_destruct\<close>
  "Recursively destruct the selected named fact, retaining ordered cases and unrelated facts"

method hoare_auto_s_disj =
  (StateRelHoare.source_hoare_unfold,
   ((match conclusion in "Hoare _ (Monad.bind state_rel_monad (Monad.bind state_rel_monad _ _) _) _" \<Rightarrow>
      \<open>StateRelHoare.source_hoare_assoc, (hoare_auto_s_disj?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (choice _ _) _) _" \<Rightarrow>
      \<open>StateRelHoare.source_hoare_choice_bind, (hoare_auto_s_disj?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (Monad.ret state_rel_monad _) _) _" \<Rightarrow>
      \<open>StateRelHoare.source_hoare_return_bind; (hoare_auto_s_disj?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (any _) _) _" \<Rightarrow>
      \<open>rule StateRelHoare.dictionary_Hoare_any_bind; (hoare_auto_s_disj?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (get _) _) _" \<Rightarrow>
      \<open>StateRelHoare.hoare_bind Hoare_get_s; rule Hoare_stateless'; hypsubst; (hoare_auto_s_disj?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (get' _) _) _" \<Rightarrow>
      \<open>StateRelHoare.hoare_bind Hoare_get'; rule Hoare_stateless'; hypsubst; (hoare_auto_s_disj?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (update _) _) _" \<Rightarrow>
      \<open>StateRelHoare.hoare_bind' Hoare_update_s; rule Hoare_state_intro; (hoare_auto_s_disj?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (update' _) _) _" \<Rightarrow>
      \<open>StateRelHoare.hoare_bind' Hoare_update'; (hoare_auto_s_disj?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (test' _) _) _" \<Rightarrow>
      \<open>rule StateRelHoare.dictionary_Hoare_assume_bind'; (hoare_auto_s_disj?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (test _) _) _" \<Rightarrow>
      \<open>StateRelHoare.hoare_bind' Hoare_assume_s; rule Hoare_stateless'; (hoare_auto_s_disj?)\<close>)
   | (match conclusion in "Hoare _ (choice _ _) _" \<Rightarrow>
      \<open>rule Hoare_choice_disj; (hoare_auto_s_disj?)\<close>)
   | (match conclusion in "Hoare _ _ _" \<Rightarrow> \<open>StateRelHoare.hoare_single_s\<close>)); Monad.source_auto)

method_setup equiv_dec_refl = \<open>
  Args.term >> (fn v => Trace_Map_Methods.simplify true v v)
\<close> "Reduce the selected lawful decision on reflexive keys"

method_setup equiv_dec_simpl = \<open>
  Args.term -- Args.term >> (fn (u,v) => Trace_Map_Methods.simplify false u v)
\<close> "Split the selected lawful equality decision, preserving positive and negative branch order"

method_setup hoare_fix_nolv_fs_auto = \<open>
  Args.typ >> (fn A =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name SetsFixedpoints_Operations.Rec}
      @{const_name SetsFixedpoints_Operations.Lfix} @{thm SetsFixedpoints_Operations.Rec_def}
      @{thm Hoare_fix_properties[unfolded SetsFixedpoints_Operations.Rec_def]} "P" "Q" A NONE)
\<close> "Abstract the main recursive specification and retain a finite auxiliary-property list"

method_setup hoare_bind'' = \<open>
  Attrib.thm >> (fn continuation => fn ctxt => Method.SIMPLE_METHOD'
    (SELECT_GOAL (resolve_tac ctxt [@{thm StateRelHoare.Hoare_bind}] 1 THEN
      resolve_tac ctxt [continuation] 2)))
\<close> "Apply the supplied continuation rule while leaving the first component obligation first"

method_setup hoare_fix_nolv_ls_auto = \<open>
  Attrib.thm -- Args.typ -- Args.term >> (fn ((rule,T),f) =>
    Trace_Fixedpoint_Methods.specification rule T f)
\<close> "Insert a typed auxiliary Hoare specification, unfolding only the supplied function in its proof"

method_setup unfold_Forall = \<open>Scan.lift Args.name >> Trace_Fixedpoint_Methods.unfold_Forall\<close>
  "Expose each finite-list specification in order and clear the original source-name view"

lemma cons_eq_singleton_app:
  "(x::'a) # xs = [x] @ xs"
  by simp

method_setup split_r = \<open>
  Scan.lift Parse.nat >> (fn n => fn ctxt => Method.SIMPLE_METHOD'
    (Trace_Common_Methods.split_right @{thms conjI iffI} n ctxt))
\<close> "Split exactly the requested right-nested conjunction or equivalence depth"

method_setup hoare_conj_n = \<open>
  Scan.lift Parse.nat >> (fn n => fn ctxt => Method.SIMPLE_METHOD'
    (Trace_Common_Methods.split_right @{thms StateRelHoare.Hoare_conj} n ctxt))
\<close> "Apply the requested number of right-nested Hoare conjunction rules"

method_setup forall_n = \<open>
  Scan.lift Parse.nat >> (fn n => fn ctxt => Method.SIMPLE_METHOD' (Trace_Common_Methods.forall_n n ctxt))
\<close> "Introduce exactly the requested finite list spine, leaving ordered head obligations"

lemma Hoare_false:
  "\<forall>P::'s \<Rightarrow> bool. \<forall>c::('s,'a) program. \<forall>Q.
    Hoare (\<lambda>_. False) c Q"
  unfolding Hoare_def by blast

end
