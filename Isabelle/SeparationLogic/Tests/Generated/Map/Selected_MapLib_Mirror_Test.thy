theory Selected_MapLib_Mirror_Test imports "SimpleC_SL.MapLib" begin
context MapLib_Operations
begin
lemma source_finite_domain_witness:
  "w \<in> store_map P m \<Longrightarrow>
    \<exists>l. distinct l \<and> (\<forall>a. a\<in>set l \<longleftrightarrow> (\<exists>b. m a=Some b))"
  unfolding store_map_def exp_def andp_def coq_prop_def by blast
lemma source_missing_key_witness:
  "w \<in> store_map_missing_i P m i \<Longrightarrow>
    \<exists>l. distinct l \<and> (\<forall>a. a\<in>set l \<longleftrightarrow> ((\<exists>b. m a=Some b) \<and> a\<noteq>i))"
  unfolding store_map_missing_i_def exp_def andp_def coq_prop_def by blast
end
context MapLibSig
begin
lemma empty_map_source_behavior:
  "logic_equiv (store_map P (\<lambda>a. None)) emp"
proof (rule store_map_empty)
  show "\<exists>l. (\<forall>a. a\<in>set l \<longleftrightarrow> (\<exists>b. None=Some b)) \<and> distinct l"
    by (rule exI[of _ "[]"], simp)
  show "\<And>a. None=None \<or> (\<forall>b. None=Some b \<longrightarrow> logic_equiv (P a b) emp)" by simp
qed
lemma split_key_keeps_source_direction:
  "m a=Some b \<Longrightarrow> derivable1 (store_map P m) (sepcon (store_map_missing_i P m a) (P a b))"
  by (rule store_map_split)
end
ML_file "Selected_Map_Dependent_Source_Requests.ML"

end
