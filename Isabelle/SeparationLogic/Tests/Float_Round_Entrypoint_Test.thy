theory Float_Round_Entrypoint_Test imports "SimpleC_SL.FloatLib" begin

lemma round_preserves_raw_value:
  fixes negative_zero :: bool
  shows "IEEE.valof (qcp_round m negative_zero x :: ('e::len,'f::len) IEEE.float) =
    IEEE.valof (qcp_round_raw m x :: ('e,'f) IEEE.float)"
  by (auto simp: qcp_round_def Let_def IEEE_Properties.val_zero)

text \<open>Exercise the public conversion, not only its support operation.\<close>
lemma public_minimum_subnormal_values:
  "IEEE.valof (fp32_of_real (IEEE.valof (fp32_of_bits 1))) = IEEE.valof (fp32_of_bits 1)"
  "IEEE.valof (fp64_of_real (IEEE.valof (fp64_of_bits 1))) = IEEE.valof (fp64_of_bits 1)"
  "IEEE.valof (fp128_of_real (IEEE.valof (fp128_of_bits 1))) = IEEE.valof (fp128_of_bits 1)"
  unfolding fp32_of_real_def fp64_of_real_def fp128_of_real_def round_preserves_raw_value
    qcp_round_raw_def fp32_of_bits_def fp64_of_bits_def fp128_of_bits_def
  by (simp_all add: qcp_round_nearest_even_exact_minimum_subnormal IEEE.bias_def)

text \<open>The source explicitly fixes mode_NE in the four arithmetic entries.
  This contract is separate from the correctness of the shared IEEE adapter.\<close>
lemma public_arithmetic_mode:
  "fp32_add = qcp_add mode_NE" "fp32_sub = qcp_sub mode_NE"
  "fp32_mul = qcp_mul mode_NE" "fp32_div = qcp_div mode_NE"
  "fp64_add = qcp_add mode_NE" "fp64_sub = qcp_sub mode_NE"
  "fp64_mul = qcp_mul mode_NE" "fp64_div = qcp_div mode_NE"
  "fp128_add = qcp_add mode_NE" "fp128_sub = qcp_sub mode_NE"
  "fp128_mul = qcp_mul mode_NE" "fp128_div = qcp_div mode_NE"
  by (fact fp32_add_def, fact fp32_sub_def, fact fp32_mul_def, fact fp32_div_def,
      fact fp64_add_def, fact fp64_sub_def, fact fp64_mul_def, fact fp64_div_def,
      fact fp128_add_def, fact fp128_sub_def, fact fp128_mul_def, fact fp128_div_def)

text \<open>Canonical exponent at the rounded result, not an arbitrary lattice.
  The paired Rocq fixture proves the same characterization of generic_format.\<close>
lemma public_canonical_format_32:
  "\<exists>z::int. rounded32 m r = of_int z *
    qcp_scale2 (fexp32 (qcp_binary_exponent (rounded32 m r)))"
  using rounded32_generic[of m r]
  by (simp add: qcp_generic_format_def qcp_cexp_def fexp32_def)

lemma public_canonical_format_64:
  "\<exists>z::int. rounded64 m r = of_int z *
    qcp_scale2 (fexp64 (qcp_binary_exponent (rounded64 m r)))"
  using rounded64_generic[of m r]
  by (simp add: qcp_generic_format_def qcp_cexp_def fexp64_def)

lemma public_canonical_format_128:
  "\<exists>z::int. rounded128 m r = of_int z *
    qcp_scale2 (fexp128 (qcp_binary_exponent (rounded128 m r)))"
  using rounded128_generic[of m r]
  by (simp add: qcp_generic_format_def qcp_cexp_def fexp128_def)

lemma zero_in_every_target_format: "qcp_generic_format emin precision 0"
  unfolding qcp_generic_format_def by (rule exI[of _ 0]) simp

end
