theory Selected_CommonAssertion_Interface_Test
  imports "SimpleC_SL.CommonAssertion"
begin

text \<open>BasePredSig has only the source storage laws. In particular it
  must not silently imply primitive unit/join laws or fix an address maximum.\<close>
interpretation empty_base: BasePredSig
  "\<lambda>(_::unit) _ _. False" "\<lambda>(_::unit). False"
  "\<lambda>_ _. {}" "\<lambda>_. {}"
  by unfold_locales auto

lemma base_model_does_not_satisfy_primitive_rules:
  "\<not> PrimitiveRuleSig (\<lambda>(_::unit) _ _. False) (\<lambda>(_::unit). False)"
proof
  assume rules: "PrimitiveRuleSig (\<lambda>(_::unit) _ _. False) (\<lambda>(_::unit). False)"
  have "\<exists>u::unit. False"
    using PrimitiveRuleSig.unit_join[OF rules] by simp
  then show False by simp
qed

end
