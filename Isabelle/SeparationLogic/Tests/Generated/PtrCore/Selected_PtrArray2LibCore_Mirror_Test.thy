theory Selected_PtrArray2LibCore_Mirror_Test imports "SimpleC_SL.PtrArray2LibCore" begin
context PtrArray2Lib_Operations
begin
lemma remove_negative_source_behavior:
  "remove_Znth (-1) [a,b] = [b]" by (simp add: remove_Znth_def)
lemma row_block_uses_pointed_address:
  "row_block (p,row) = ElemArray.full p (Zlength row) row"
  by (simp add: row_block_def)
lemma undefined_is_pointer_table_only:
  "undef_full x n = PtrArray.undef_full x n" by (rule undef_full_def)
lemma missing_keeps_pointer_identity:
  "w \<in> missing_i x n i row_ptr rows \<Longrightarrow>
    \<exists>ps. Zlength ps=n \<and> Zlength rows=n \<and> row_ptr=Znth i ps 0"
  unfolding missing_i_def exp_def andp_def coq_prop_def by blast
end
context PtrArray2Lib
begin
lemma pointer_row_count:
  "derivable1 (full x n rows) (coq_prop (Zlength rows=n))" by (rule full_Zlength)

end
ML_file "Selected_PtrCore_Dependent_Source_Requests.ML"

end
