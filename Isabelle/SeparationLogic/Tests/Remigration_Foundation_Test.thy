theory Remigration_Foundation_Test
  imports SimpleC_SL.Mem SimpleC_SL.IntLib
begin

lemma noninit_update_retains_other_addresses:
  "p \<noteq> q \<Longrightarrow> mem_noninit_update m p q = m q"
  by (simp add: mem_noninit_update_def)

lemma inclusion_observes_every_owned_cell:
  "mem_incl a b \<Longrightarrow> a p \<noteq> Noperm \<Longrightarrow> b p = a p"
  by (simp add: mem_incl_def)

end
