theory Proper_Interface_Test
  imports "Unifysl.List_Func_ext" "Unifysl.IterSepcon" "Unifysl.PropositionalRewriteClass"
begin

lemma heterogeneous_fold:
  "Proper (respectful (list_all2 (=)) (respectful (=) (=)))
    (\<lambda>xs (e::int). foldl (\<lambda>a (n::nat). a + int n) e xs)"
  by (rule proper_fold_left) (simp add: Proper_def respectful_def)

lemma converse_input_is_necessary:
  "\<not> Proper (respectful ((\<le>) :: nat \<Rightarrow> nat \<Rightarrow> bool)
     (respectful (\<le>) (\<longrightarrow>))) (\<le>)"
  unfolding Proper_def respectful_def
  by (metis le_refl not_one_le_zero zero_le_one)

context BasicDeduction
begin
lemma use_source_contract:
  assumes "derivable1 b a" "derivable1 c d" "derivable1 a c"
  shows "derivable1 b d"
  using derivable1_proper_derivable1 assms unfolding Proper_def respectful_def by blast
end

ML \<open>
val _ = if null (Thm_Deps.all_oracles @{thms heterogeneous_fold
    converse_input_is_necessary BasicDeduction.use_source_contract}) then ()
  else error "Unexpected Proper interface oracle";
\<close>
end
