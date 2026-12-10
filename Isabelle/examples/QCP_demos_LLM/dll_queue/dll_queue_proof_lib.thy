theory dll_queue_proof_lib imports dll_queue_goal begin

lemma sep_left_comm__queue_resources:
  "DerivedNamesSig.sepcon FunAssertion.SL.join P (DerivedNamesSig.sepcon FunAssertion.SL.join Q R) =
   DerivedNamesSig.sepcon FunAssertion.SL.join Q (DerivedNamesSig.sepcon FunAssertion.SL.join P R)"
  by (metis sll_lib.QCP32BE_Operations.sep_assoc sll_lib.QCP32BE_Operations.sep_comm)

lemma sep_mono__queue_resources:
  "P \<subseteq> P' \<Longrightarrow> Q \<subseteq> Q' \<Longrightarrow>
   DerivedNamesSig.sepcon FunAssertion.SL.join P Q \<subseteq>
   DerivedNamesSig.sepcon FunAssertion.SL.join P' Q'"
proof -
  assume P: "P \<subseteq> P'" and Q: "Q \<subseteq> Q'"
  have A: "DerivedNamesSig.sepcon FunAssertion.SL.join P Q \<subseteq>
    DerivedNamesSig.sepcon FunAssertion.SL.join P Q'"
    by (rule sll_lib.QCP32BE_Operations.sep_subset[OF Q])
  have B: "DerivedNamesSig.sepcon FunAssertion.SL.join P Q' \<subseteq>
    DerivedNamesSig.sepcon FunAssertion.SL.join P' Q'"
    using sll_lib.QCP32BE_Operations.sep_subset[OF P, where A=Q']
    by (simp only: sll_lib.QCP32BE_Operations.sep_comm)
  show ?thesis by (rule subset_trans[OF A B])
qed

lemma andp_assoc__queue_resources:
  "DerivedNamesSig.andp (DerivedNamesSig.andp P Q) R =
   DerivedNamesSig.andp P (DerivedNamesSig.andp Q R)"
  by (auto simp: DerivedNamesSig.andp_def)
end
