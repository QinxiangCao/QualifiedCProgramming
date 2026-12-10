theory HOL_Sets_Model
  imports FP.SetsFixedpoints
begin

text \<open>
  A model for the concrete predicate carriers used by StateRel programs.
  This is not a restriction on the public abstract SETS-based declarations.
\<close>

text \<open>The operations locale exports an unconditional public definition
  theorem, so no raw definition axiom needs to be recovered.\<close>
lemmas Lfix_data_definition = SetsFixedpoints_Operations.Lfix_def
lemma Lfix_data_equation:
  "SetsFixedpoints_Operations.Lfix initial U F = U (\<lambda>n. (F ^^ n) initial)"
  by (simp only: Lfix_data_definition)

locale hol_sets_model =
  fixes carrier_type :: "'a::complete_boolean_algebra itself"
begin

interpretation S: SetsFixedpoints_Context
  "Orderings.top::'a" "Orderings.bot" "\<lambda>P. if P then Orderings.top else Orderings.bot" uminus inf sup
  "\<lambda>F::nat \<Rightarrow> 'a. INF n. F n" "\<lambda>F::nat \<Rightarrow> 'a. SUP n. F n"
  "(=)" "(\<le>)"
  "\<lambda>P x. if P x then Orderings.top else Orderings.bot" id
  "\<lambda>P Q x. inf (P x) (Q x)" "\<lambda>P Q x. sup (- P x) (Q x)"
  "\<lambda>F. INF x. F x" "\<lambda>F. SUP x. F x"
  "\<lambda>x _. x" "\<lambda>P Q x. P x \<le> Q x"
  apply unfold_locales
  apply (auto simp: SUP_le_iff le_INF_iff SUP_inf inf_sup_distrib2 inf_shunt
      Sets.general_union_def Sets.general_intersect_def
      split: if_splits intro: order_trans INF_lower2 SUP_upper2)
  done

lemma model_axioms:
  "SetsFixedpoints_Context
  (Orderings.top::'a) (Orderings.bot) (\<lambda>P. if P then Orderings.top else Orderings.bot) uminus inf sup
  (\<lambda>F::nat \<Rightarrow> 'a. INF n. F n) (\<lambda>F::nat \<Rightarrow> 'a. SUP n. F n)
  ((=)) ((\<le>))
  (\<lambda>P x. if P x then Orderings.top else Orderings.bot) id
  (\<lambda>P Q x. inf (P x) (Q x)) (\<lambda>P Q x. sup (- P x) (Q x))
  (\<lambda>F. INF x. F x) (\<lambda>F. SUP x. F x)
  (\<lambda>x _. x) (\<lambda>P Q x. P x \<le> Q x)"
  by (unfold SetsFixedpoints_Context_def; rule S.SETS_General_Properties_axioms)

lemma source_Lfix:
  "SetsFixedpoints_Operations.Lfix (Orderings.bot::'a) (\<lambda>T. SUP n. T n) F =
    (SUP n. (F ^^ n) Orderings.bot)"
  by (rule S.Lfix_def)

lemma source_continuous:
  "SSeq_Continuous_Operations.sseq_continuous
    (\<lambda>T::nat \<Rightarrow> 'a. SUP n. T n) (\<le>) UB EB f
    \<longleftrightarrow> (\<forall>T. (\<forall>n. T n \<le> T (Suc n)) \<longrightarrow>
      EB (f (SUP n. T n)) (UB (\<lambda>n. f (T n))))"
  by (simp add: SSeq_Continuous_Operations.sseq_continuous_def
      SetsFixedpoints_Operations.sseq_mono_def)

end
end
