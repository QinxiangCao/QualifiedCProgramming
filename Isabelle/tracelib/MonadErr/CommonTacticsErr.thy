theory CommonTacticsErr
  imports MonadLib.MonadErrHoare Trace_Common_Support
begin

method_setup my_destruct = \<open>Scan.lift Args.name >> Trace_Common_Methods.my_destruct\<close>
  "Recursively destruct the selected named fact with source-name case fields"

lemma Hoare_false:
  "\<forall>P::'s\<Rightarrow>bool. \<forall>c::('s,'a) program. \<forall>Q.
    Hoare (\<lambda>_.False) c Q"
  unfolding Hoare_def by blast

method_setup hoare_cons_pre = \<open>
  Attrib.thm >> (fn first => Monad_Methods.consequence_method (SOME @{thm Hoare_cons_pre}) NONE first)
\<close> "Apply the supplied error-monad rule after precondition consequence"

method_setup hoare_cons_post = \<open>
  Attrib.thm >> (fn first => Monad_Methods.consequence_method NONE (SOME @{thm Hoare_cons_post}) first)
\<close> "Apply the supplied error-monad rule after postcondition consequence"

method_setup hoare_cons = \<open>
  Attrib.thm >> (fn first => Monad_Methods.consequence_method
    (SOME @{thm Hoare_cons_pre}) (SOME @{thm Hoare_cons_post}) first)
\<close> "Apply the supplied error-monad rule after both consequence rules"

method_setup hoare_fix_lv_auto_conj' = \<open>
  Args.typ -- Args.typ -- Args.term >> (fn ((A,C),c) =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name OmegaFix_Operations.Rec}
      @{const_name OmegaFix_Operations.BW_fix} @{thm OmegaFix_Operations.Rec_def}
      @{thm Hoare_BW_fix_logicv_conj'} "P1" "Q1" A (SOME (C,c)))
\<close> "Abstract the supplied argument type, logical-variable type and value into recursive invariants"

end
