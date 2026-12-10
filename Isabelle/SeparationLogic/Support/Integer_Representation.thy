theory Integer_Representation
  imports CompCert_Lib.Integers
begin

text \<open>Proof-only bridge for the CompCert byte equivalence relation.
  Public source definitions continue to use Byte.eqm.\<close>

lemma Byte_eqm_mod:
  "Byte.eqm x y \<longleftrightarrow> x mod 256 = y mod 256"
proof -
  have positive: "(0::int) < 256" by simp
  have left: "Zbits.eqmod 256 x (x mod 256)"
    by (rule Zbits.eqmod_mod[OF positive])
  have right: "Zbits.eqmod 256 y (y mod 256)"
    by (rule Zbits.eqmod_mod[OF positive])
  have "Zbits.eqmod 256 x y \<longleftrightarrow> x mod 256 = y mod 256"
    using Zbits.eqmod_mod_eq[OF positive] left right
      Zbits.eqmod_sym Zbits.eqmod_trans by metis
  then show ?thesis by (simp add: Byte.eqm_def Byte.modulus_def)
qed

end
