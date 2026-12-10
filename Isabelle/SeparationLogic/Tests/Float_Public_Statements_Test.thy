theory Float_Public_Statements_Test imports "SimpleC_SL.FloatLib" begin

text \<open>The nine public source Lemmas, with their representation predicates
  made explicit. The canonical-grid bridge is proved separately on both sides.\<close>

lemma source_fp32_nan_payload_valid: "qcp_nan_pl 24 fp32_nan_payload"
  by (rule fp32_nan_payload_valid)
lemma source_fp64_nan_payload_valid: "qcp_nan_pl 53 fp64_nan_payload"
  by (rule fp64_nan_payload_valid)
lemma source_fp128_nan_payload_valid: "qcp_nan_pl 113 fp128_nan_payload"
  by (rule fp128_nan_payload_valid)

lemma source_bits_of_float_value_range:
  "bits_of_float_value v = Some z \<Longrightarrow> 0 \<le> z \<and> z \<le> Int.max_unsigned"
  by (rule bits_of_float_value_range)
lemma source_bits_of_double_value_range:
  "bits_of_double_value v = Some z \<Longrightarrow> 0 \<le> z \<and> z \<le> Int64.max_unsigned"
  by (rule bits_of_double_value_range)
lemma source_bits_of_long_double_value_range:
  "bits_of_long_double_value v = Some z \<Longrightarrow> 0 \<le> z \<and> z \<le> max_unsigned_128"
  by (rule bits_of_long_double_value_range)

lemma source_rounded32_generic:
  "qcp_generic_format (-149) 24 (rounded32 m r)"
  by (rule rounded32_generic)
lemma source_rounded64_generic:
  "qcp_generic_format (-1074) 53 (rounded64 m r)"
  by (rule rounded64_generic)
lemma source_rounded128_generic:
  "qcp_generic_format (-16494) 113 (rounded128 m r)"
  by (rule rounded128_generic)

end
