theory Cross_Carrier_Continuity_Test
  imports FP.SetsFixedpoints
begin

context SSeq_Continuous_Operations
begin

lemma cross_carrier_definition:
  "sseq_continuous f \<longleftrightarrow>
   (\<forall>T. (\<forall>n. A_included (T n) (T (Suc n))) \<longrightarrow>
     B_equiv (f (A_indexed_union T)) (B_indexed_union (\<lambda>n. f (T n))))"
  by (simp add: sseq_continuous_def sseq_mono_def)

text \<open>
  The source and result carriers are independent locale type parameters.  The
  result dictionary contributes operations but no SETS_Properties laws.
\<close>

lemma different_carriers_and_operations:
  assumes result_constant: "\<And>T. B_equiv b (B_indexed_union (\<lambda>n. b))"
  shows "sseq_continuous (\<lambda>_::'a. b)"
  using result_constant by (simp add: cross_carrier_definition)

lemma codomain_operation_is_observable:
  assumes mono: "sseq_mono T"
    and differs: "\<not> B_equiv (f (A_indexed_union T))
      (B_indexed_union (\<lambda>n. f (T n)))"
  shows "\<not> sseq_continuous f"
  using mono differs unfolding sseq_continuous_def by blast

lemma independent_equivalence_is_observable:
  assumes universal: "\<And>x y. B_equiv x y"
  shows "sseq_continuous f"
  using universal unfolding sseq_continuous_def by blast

end

end
