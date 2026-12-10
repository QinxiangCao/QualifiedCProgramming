theory Selected_Assertion_Mirror_Test imports "SimpleC_SL.Assertion" begin
interpretation memory: SL by unfold_locales

lemma memory_signature:
  "SeparationLogicSig SL.join SL.is_unit SL.mstore SL.mstore_noninit"
  by (rule memory.signature.SeparationLogicSig_axioms)

lemma integer_byte_not_truncated:
  "single_byte_mem p (v::int) p = value v"
  by simp

lemma stored_byte_source_body:
  "m \<in> SL.mstore p v \<longleftrightarrow>
    (\<exists>w. Byte.eqm v w \<and> m = single_byte_mem p w)"
  by (simp add: SL.mstore_def)


end
