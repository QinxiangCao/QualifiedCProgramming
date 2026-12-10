theory longest_increasing_subsequence_proof_lib imports longest_increasing_subsequence_goal begin

lemma sep_swap__lis:
  assumes C: "\<And>x y z. J x y z \<Longrightarrow> J y x z"
  shows "DerivedNamesSig.sepcon J (DerivedNamesSig.sepcon J A B) Cc =
    DerivedNamesSig.sepcon J (DerivedNamesSig.sepcon J B A) Cc"
  unfolding DerivedNamesSig.sepcon_def using C by blast
end
