theory sll_queue_proof_lib imports sll_queue_goal begin

lemma sep_left_comm__queue:
  "DerivedNamesSig.sepcon FunAssertion.SL.join P
    (DerivedNamesSig.sepcon FunAssertion.SL.join Q R) =
   DerivedNamesSig.sepcon FunAssertion.SL.join Q
    (DerivedNamesSig.sepcon FunAssertion.SL.join P R)"
  by (metis sll_lib.QCP32BE_Operations.sep_assoc sll_lib.QCP32BE_Operations.sep_comm)
end
