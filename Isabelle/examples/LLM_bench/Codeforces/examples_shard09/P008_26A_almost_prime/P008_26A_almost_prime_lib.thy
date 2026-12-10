theory P008_26A_almost_prime_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
    "HOL-Computational_Algebra.Primes" "AUXLib.AUX_NumberTheory"
begin

definition Pre :: "int \<Rightarrow> bool" where
  "Pre n = True"

definition AlmostPrime :: "int \<Rightarrow> bool" where
  "AlmostPrime x = (\<exists>p q. Znumtheory.prime p \<and> Znumtheory.prime q \<and> p \<noteq> q \<and>
    p dvd x \<and> q dvd x \<and> (\<forall>r. Znumtheory.prime r \<longrightarrow> r dvd x \<longrightarrow> r = p \<or> r = q))"

definition Spec :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "Spec n out = (out = Finite_Operations.set_card
    (finite_Z_range' 1 (n+1) AlmostPrime)
    (\<lambda>x. 1 \<le> x \<and> x < n+1 \<and> AlmostPrime x))"

lemma source_prime_integer:
  "Znumtheory.prime p \<longleftrightarrow> prime (p::int)"
  by (rule Znumtheory.prime_eq_native)

lemma almost_prime_candidates_finite:
  "Finite (\<lambda>x. 1 \<le> x \<and> x < n+1 \<and> AlmostPrime x)
    (finite_Z_range' 1 (n+1) AlmostPrime)"
  by (rule finite_Z_range'_valid)

lemma Spec_card:
  "Spec n out \<longleftrightarrow> out = int (card {x. 1 \<le> x \<and> x < n+1 \<and> AlmostPrime x})"
  unfolding Spec_def Finite_Operations.set_card_def
  using Finite.set_sum_equation[OF almost_prime_candidates_finite, where f="\<lambda>_. 1"]
  by simp

end
