theory sll_proof_lib imports sll_goal begin

lemma sep_left_comm__append_lists:
  "Interface.DerivedNamesSig.sepcon FunAssertion.SL.join P
    (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join Q R) =
   Interface.DerivedNamesSig.sepcon FunAssertion.SL.join Q
    (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join P R)"
proof -
  let ?s = "Interface.DerivedNamesSig.sepcon FunAssertion.SL.join"
  have "?s P (?s Q R) = ?s (?s P Q) R"
    by (rule sll_lib.QCP32BE_Operations.sep_assoc[symmetric])
  also have "... = ?s (?s Q P) R"
    by (rule arg_cong[where f="\<lambda>X. ?s X R"], rule sll_lib.QCP32BE_Operations.sep_comm)
  also have "... = ?s Q (?s P R)"
    by (rule sll_lib.QCP32BE_Operations.sep_assoc)
  finally show ?thesis .
qed

lemma combine_frame__append_lists:
  assumes S: "P \<subseteq> Q"
    and C: "Interface.DerivedNamesSig.sepcon FunAssertion.SL.join A Q \<subseteq> T"
  shows "Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
    (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join P A) R
    \<subseteq> Interface.DerivedNamesSig.sepcon FunAssertion.SL.join T R"
proof -
  have M: "Interface.DerivedNamesSig.sepcon FunAssertion.SL.join A P \<subseteq> T"
    using sll_lib.QCP32BE_Operations.sep_subset[OF S] C by blast
  have N: "Interface.DerivedNamesSig.sepcon FunAssertion.SL.join R
      (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join A P)
    \<subseteq> Interface.DerivedNamesSig.sepcon FunAssertion.SL.join R T"
    by (rule sll_lib.QCP32BE_Operations.sep_subset[OF M])
  show ?thesis using N by (simp only: sll_lib.QCP32BE_Operations.sep_comm)
qed

lemma append_frame__append_lists:
  assumes S: "P \<subseteq> Q"
    and C: "Interface.DerivedNamesSig.sepcon FunAssertion.SL.join A Q \<subseteq> T"
  shows "Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
    (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
      (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
        (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
          (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join P A) U) V) W) Y
    \<subseteq> Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
      (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
        (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
          (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join U V) T) W) Y"
proof -
  note F = combine_frame__append_lists[OF S C,
    where R="Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
      (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
        (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join U V) W) Y"]
  show ?thesis using F
    by (simp only: sll_lib.QCP32BE_Operations.sep_assoc
      sll_lib.QCP32BE_Operations.sep_comm sep_left_comm__append_lists)
qed

lemma append_long_frame__append_lists:
  assumes S: "P \<subseteq> Q"
    and C: "Interface.DerivedNamesSig.sepcon FunAssertion.SL.join A Q \<subseteq> T"
  shows "Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
    (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
      (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
        (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
          (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join P U) V) A) W) Y
    \<subseteq> Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
      (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
        (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
          (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join U V) T) W) Y"
proof -
  note F = append_frame__append_lists[OF S C, where U=U and V=V and W=W and Y=Y]
  show ?thesis using F
    by (simp only: sll_lib.QCP32BE_Operations.sep_assoc
      sll_lib.QCP32BE_Operations.sep_comm sep_left_comm__append_lists)
qed

lemma zero_resource__append_lists:
  assumes "m \<in> sll_lib.QCP32BE_Operations.sll 0 l"
  shows "l = [] \<and> m \<in> Interface.DerivedNamesSig.emp FunAssertion.SL.is_unit"
  using sll_lib.QCP32BE_Operations.sll_zero[where x=0 and l=l] assms
  unfolding Interface.DerivedNamesSig.derivable1_def
    Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
  by (auto simp: CNotation.NULL_def split: if_splits)
end
