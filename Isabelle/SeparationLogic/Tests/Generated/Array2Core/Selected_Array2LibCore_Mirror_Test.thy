theory Selected_Array2LibCore_Mirror_Test imports "SimpleC_SL.Array2LibCore" begin

context Array2Lib_Operations
begin
lemma source_row_address:
  "row_addr x m i = x+i*m*sizeA" by (rule row_addr_def)
lemma source_row_interface:
  "row_store m x i row = ElemArray.full (row_addr x m i) m row"
  by (rule row_store_def)
lemma source_mixed_row_interface:
  "mixed_row_store m x i row = ElemArray.mixed_full (row_addr x m i) m row"
  by (rule mixed_row_store_def)
end

context Array2Lib
begin
lemma row_width_preserved:
  "derivable1 (row_store m x i row) (coq_prop (Zlength row=m))"
  unfolding row_store_def by (rule ElemArray.full_Zlength)
lemma outer_row_count_preserved:
  "derivable1 (full x n m rows) (coq_prop (Zlength rows=n))"
  by (rule full_Zlength)
lemma row_initialization_forgetting:
  "derivable1 (mixed_row_store m x i row) (undef_row_store m x i)"
  by (rule mixed_row_store_to_undef_row_store)


end

ML_file "Selected_Array2Core_Dependent_Source_Requests.ML"


end
