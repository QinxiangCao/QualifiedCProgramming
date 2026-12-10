theory functional_queue_proof_lib imports functional_queue_goal begin

lemma sep_left_comm__queue:
  "DerivedNamesSig.sepcon FunAssertion.SL.join P
    (DerivedNamesSig.sepcon FunAssertion.SL.join Q R) =
   DerivedNamesSig.sepcon FunAssertion.SL.join Q
    (DerivedNamesSig.sepcon FunAssertion.SL.join P R)"
proof -
  let ?S = "DerivedNamesSig.sepcon FunAssertion.SL.join"
  have "?S P (?S Q R) = ?S (?S P Q) R"
    by (rule sll_lib.QCP32BE_Operations.sep_assoc[symmetric])
  also have "... = ?S (?S Q P) R"
    by (rule arg_cong[OF sll_lib.QCP32BE_Operations.sep_comm])
  also have "... = ?S Q (?S P R)"
    by (rule sll_lib.QCP32BE_Operations.sep_assoc)
  finally show ?thesis .
qed
end
