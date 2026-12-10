theory Trace_Common_Support
  imports MonadLib.Monad
begin

lemma source_Forall_nil: "list_all P []"
  by simp

lemma source_Forall_cons: "P x \<Longrightarrow> list_all P xs \<Longrightarrow> list_all P (x#xs)"
  by simp

lemma source_Forall_head: "list_all P (x#xs) \<Longrightarrow> P x"
  by simp

lemma source_Forall_tail: "list_all P (x#xs) \<Longrightarrow> list_all P xs"
  by simp

ML_file "Trace_Common_Methods.ML"

end
