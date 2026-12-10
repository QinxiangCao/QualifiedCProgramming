theory max_sum_increasing_sequence_proof_lib imports max_sum_increasing_sequence_goal begin

lemma swap_prefix__msis:
  "DerivedNamesSig.sepcon FunAssertion.SL.join P Q =
    DerivedNamesSig.sepcon FunAssertion.SL.join Q P"
  unfolding DerivedNamesSig.sepcon_def
  by (auto intro: FunAssertion.SL.join_comm)
end
