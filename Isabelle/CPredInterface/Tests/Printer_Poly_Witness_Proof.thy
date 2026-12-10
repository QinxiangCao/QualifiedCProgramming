theory Printer_Poly_Witness_Proof imports Printer_Poly_Witness_Goal begin
context begin
interpretation v: Poly_Operations by unfold_locales
unbundle qcp_sac
lemma proof_of_reverse_entail_wit_2_split_goal_1 [poly_proofs]: "v.reverse_entail_wit_2_split_goal_1 TYPE('a)"
  by (simp add: append_assoc)

lemma proof_of_reverse_entail_wit_4_split_goal_1 [poly_proofs]: "v.reverse_entail_wit_4_split_goal_1 TYPE('a)"
  by (simp add: append_assoc)

lemma proof_of_two_types [poly_proofs]: "v.two_types TYPE('a) TYPE('b)"
  by (simp add: rev_map)

lemma proof_of_default_value [poly_proofs]: "v.default_value TYPE('a)"
  by (simp add: Znth_def)

lemma proof_of_ordered [poly_proofs]: "v.ordered TYPE('ordered::linorder)"
  by simp

lemma proof_of_type_independent [poly_proofs]: "v.type_independent TYPE('a)"
  by simp

lemma proof_of_spatial_all [poly_proofs]: "v.spatial_all TYPE('a)"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.allp_def by blast
lemma concrete: "v.two_types TYPE(int) TYPE(bool)"
   by (simp add: rev_map)
lemma merged: "v.two_types TYPE('a) TYPE('a)"
   by (simp add: rev_map)
lemma extra_sort: "v.default_value TYPE('extra::linorder)"
   by (simp add: Znth_def)

end
end
