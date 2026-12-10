theory integer_divide_proof_lib imports integer_divide_goal begin

lemma remainder_one__division:
  fixes i :: int
  assumes "2 \<le> i"
  shows "zrem 1 i = 1"
  using assms unfolding zrem_def signed_modulo_int_def
  by (simp add: abs_of_pos zsgn_def)

lemma sep_comm__division:
  assumes "PrimitiveRuleSig J U"
  shows "DerivedNamesSig.sepcon J A B = DerivedNamesSig.sepcon J B A"
proof -
  interpret P: PrimitiveRuleSig J U by fact
  show ?thesis unfolding DerivedNamesSig.sepcon_def
    by (auto intro: P.join_comm)
qed

lemma sep_assoc__division:
  assumes "PrimitiveRuleSig J U"
  shows "DerivedNamesSig.sepcon J (DerivedNamesSig.sepcon J A B) C =
    DerivedNamesSig.sepcon J A (DerivedNamesSig.sepcon J B C)"
proof -
  interpret R: PrimitiveRuleSig J U by fact
  interpret P: LogicTheoremSig J U by unfold_locales
  show ?thesis
    using P.isabelle_sepcon_assoc_left_to_right[of A B C]
      P.isabelle_sepcon_assoc_right_to_left[of A B C]
    unfolding DerivedNamesSig.derivable1_def by blast
qed

lemma sep_left_comm__division:
  assumes P: "PrimitiveRuleSig J U"
  shows "DerivedNamesSig.sepcon J A (DerivedNamesSig.sepcon J B C) =
    DerivedNamesSig.sepcon J B (DerivedNamesSig.sepcon J A C)"
  by (simp only: sep_assoc__division[OF P, symmetric]
    sep_comm__division[OF P, of A B])
end
