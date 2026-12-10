theory Zbits_Test
  imports CompCert_Lib.Zbits
begin

lemma eqmod_positive_example: "eqmod 8 19 3"
  unfolding eqmod_def by (rule exI[where x=2]) simp

lemma eqmod_negative_example: "eqmod 8 (-5) 3"
  unfolding eqmod_def by (rule exI[where x="-1"]) simp

lemma eqmod_rejects_different_residues: "\<not> eqmod 8 4 3"
proof
  assume related: "eqmod 8 4 3"
  have "(4::int) mod 8 = 3 mod 8"
    by (rule eqmod_mod_eq_aux[OF _ related]) simp
  then show False by simp
qed

lemma eqmod_equivalence:
  assumes "eqmod m a b" "eqmod m b c"
  shows "eqmod m c a"
  using eqmod_sym eqmod_trans assms by blast

lemma negative_testbit_examples:
  "Ztestbit (-1) 0 \<and> Ztestbit (-1) 20 \<and>
   Ztestbit (-2) 1 \<and> \<not> Ztestbit (-2) 0"
  by (simp add: Ztestbit_def)

lemma size_examples:
  "Zsize 0 = 0 \<and> Zsize 1 = 1 \<and> Zsize 8 = 4"
  by eval

end
